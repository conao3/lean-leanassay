import Std.Data.HashMap

namespace Verina

open Std

@[reducible]
def majorityElement_precond (nums : List Int) : Prop :=
  nums.length > 0 ∧ nums.any (fun x => nums.count x > nums.length / 2)

def majorityElement (nums : List Int) (_h_precond : majorityElement_precond (nums)) : Int :=
  Id.run do
    let mut counts : HashMap Int Nat := {}
    let n := nums.length
    for x in nums do
      let count := counts.getD x 0
      counts := counts.insert x (count + 1)
    match counts.toList.find? (fun (_, c) => c > n / 2) with
    | some (k, _) => k
    | none      => 0

@[reducible]
def majorityElement_postcond (nums : List Int) (result: Int) (_h_precond : majorityElement_precond (nums)) : Prop :=
  let n := nums.length
  (nums.count result) > n / 2
  ∧ ∀ x ∈ nums, x ≠ result → nums.count x ≤ n / 2

private theorem tally (xs : List Int) (m : HashMap Int Nat) (x : Int) :
    (Id.run (forIn xs m fun y counts =>
      pure (ForInStep.yield (counts.insert y (counts.getD y 0 + 1))))).getD x 0 =
      m.getD x 0 + xs.count x := by
  induction xs generalizing m with
  | nil => simp
  | cons y ys ih =>
    rw [List.forIn_cons, List.count_cons]
    change (Id.run (forIn ys (m.insert y (m.getD y 0 + 1)) fun z counts =>
      pure (ForInStep.yield (counts.insert z (counts.getD z 0 + 1))))).getD x 0 = _
    rw [ih, HashMap.getD_insert]
    by_cases h : y = x <;> simp [h, Ne.symm] <;> omega

private theorem distinct_counts_le_length (xs : List Int) {x y : Int} (hne : x ≠ y) :
    xs.count x + xs.count y ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    rw [List.count_cons, List.count_cons, List.length_cons]
    by_cases hx : z = x
    · subst z
      simp [hne]
      omega
    · by_cases hy : z = y
      · subst z
        simp [hx]
        omega
      · simp [hx, hy]
        omega

theorem majorityElement_spec_satisfied (nums: List Int) (h_precond : majorityElement_precond (nums)) :
    majorityElement_postcond (nums) (majorityElement (nums) h_precond) h_precond := by
  let counts : HashMap Int Nat := Id.run (forIn nums ({} : HashMap Int Nat) fun y counts =>
    pure (ForInStep.yield (counts.insert y (counts.getD y 0 + 1))))
  let large : Int × Nat → Bool := fun (_, c) => c > nums.length / 2
  have count_eq (x : Int) : counts.getD x 0 = nums.count x := by
    unfold counts
    rw [tally]
    simp
  change (let result := match counts.toList.find? large with | some (k, _) => k | none => 0
          nums.count result > nums.length / 2 ∧
            ∀ x ∈ nums, x ≠ result → nums.count x ≤ nums.length / 2)
  cases hfind : counts.toList.find? large with
  | none =>
    obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h_precond.2
    have hget := count_eq x
    rw [HashMap.getD_eq_getD_getElem?] at hget
    have hentry : (x, nums.count x) ∈ counts.toList := by
      apply HashMap.mem_toList_iff_getElem?_eq_some.mpr
      cases he : counts[x]? with
      | none => simp [he] at hget; simp at hx; omega
      | some c => simp [he] at hget; simp [hget]
    exact False.elim ((List.find?_eq_none.mp hfind _ hentry) hx)
  | some pair =>
    obtain ⟨k, c⟩ := pair
    have hc := List.find?_some hfind
    have hkey := HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some hfind)
    have hget := count_eq k
    rw [HashMap.getD_eq_getD_getElem?, hkey] at hget
    have hm : nums.count k > nums.length / 2 := by
      simpa [large, ← hget] using hc
    refine ⟨hm, ?_⟩
    intro x _ hne
    change x ≠ k at hne
    change nums.count x ≤ nums.length / 2
    have hsum := distinct_counts_le_length nums hne
    omega

end Verina
