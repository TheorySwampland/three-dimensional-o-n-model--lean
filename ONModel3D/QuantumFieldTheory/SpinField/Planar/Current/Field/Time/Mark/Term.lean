module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Order

/-! An individual ordered component costs at most its physical time moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average Trail

open Component (toField toField_nil toField_cons)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

theorem site_nonneg (y : V) (l : List V) {F : Weight V} (hF : 0 ≤ F) :
    0 ≤ toField R y l F := by
  induction l generalizing y with
  | nil => exact endAt_nonneg R y hF
  | cons x l ih => exact line_nonneg _ (ih x) y x

theorem field_nonneg (l : List V) {F : Weight V} (hF : 0 ≤ F) :
    0 ≤ fromField R l F := by
  cases l with
  | nil => exact Trail.field_nonneg R.base (half R) (half_nonneg R) hF
  | cons x l => exact endAt_nonneg R x (site_nonneg R x l hF)

omit [DecidableEq V] [Fintype V] in
private theorem member_le (f : List V → ℝ) (hf : ∀ l, 0 ≤ f l)
    {k l : List V} (h : k.Perm l) : f k ≤ (l.permutations'.map f).sum := by
  refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨k,List.mem_permutations'.mpr h,rfl⟩)
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact hf j

theorem site_le_of_perm (y : V) {k l : List V} (h : k.Perm l) :
    toField R y k (partition R) full / R.Z 1 ≤ fromSite R y (l.map time).prod := by
  rw [fromSite_prod]
  exact member_le (fun j => toField R y j (partition R) full / R.Z 1)
    (fun j => div_nonneg (site_nonneg R y j (partition_nonneg R) full) (R.Z_pos 1).le) h

theorem site_le (y : V) (l : List V) :
    toField R y l (partition R) full / R.Z 1 ≤ fromSite R y (l.map time).prod :=
  site_le_of_perm R y (.refl _)

theorem twice_field_le {k l : List V} (h : k.Perm l) :
    2 * fromField R k (partition R) full / R.Z 1 ≤ expectation R (l.map time).prod := by
  rw [expectation_prod]
  exact member_le (fun j => 2 * fromField R j (partition R) full / R.Z 1)
    (fun j => div_nonneg (mul_nonneg zero_le_two
      (field_nonneg R j (partition_nonneg R) full)) (R.Z_pos 1).le) h

theorem field_le_of_perm (x : V) {k l : List V} (h : (x :: k).Perm l) :
    endAt R x (toField R x k (partition R)) full / R.Z 1 ≤
      expectation R (l.map time).prod := by
  refine le_trans ?_ (twice_field_le R h)
  refine div_le_div_of_nonneg_right ?_ (R.Z_pos 1).le
  rw [fromField_cons,two_mul]
  exact le_add_of_nonneg_left (endAt_nonneg R x (site_nonneg R x k (partition_nonneg R)) full)

theorem field_le (x : V) (l : List V) :
    endAt R x (toField R x l (partition R)) full / R.Z 1 ≤
      expectation R ((x :: l).map time).prod :=
  field_le_of_perm R x (.refl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
