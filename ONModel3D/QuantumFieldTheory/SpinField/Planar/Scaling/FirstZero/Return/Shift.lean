module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Shift.Space

/-! Forward and backward translation are inverse on free ultrafilters.
The exceptional value at zero for truncated subtraction is discarded
because every ultrafilter in the space contains the positive tail. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return

open Filter

theorem Tail.map_le {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) (U : Tail) :
    (U.val.map f : Filter ℕ) ≤ atTop := by
  rw [Ultrafilter.coe_map]
  exact hf.mono_left U.property

theorem Tail.continuous_map (f : ℕ → ℕ) :
    Continuous (fun U : Tail => U.val.map f) := by
  refine ultrafilterBasis_is_basis.continuous_iff.mpr ?_
  rintro _ ⟨s,rfl⟩
  exact (ultrafilter_isOpen_basic (f ⁻¹' s)).preimage continuous_subtypeVal

theorem Tail.map_inverse {f g : ℕ → ℕ} (U : Tail) (h : g ∘ f =ᶠ[atTop] id) :
    (U.val.map f).map g = U.val := by
  apply Ultrafilter.coe_injective
  rw [Ultrafilter.map_map, Ultrafilter.coe_map, Filter.map_congr (h.filter_mono U.property),
    Filter.map_id]

def shift : Tail ≃ₜ Tail where
  toFun U := ⟨U.val.map (fun k => k+1), Tail.map_le (tendsto_add_atTop_nat 1) U⟩
  invFun U := ⟨U.val.map (fun k => k-1), Tail.map_le (tendsto_sub_atTop_nat 1) U⟩
  left_inv U := Subtype.ext (Tail.map_inverse U (Eventually.of_forall fun k => Nat.add_sub_cancel k 1))
  right_inv U := Subtype.ext (Tail.map_inverse U ((eventually_ge_atTop 1).mono fun _ hk =>
    Nat.sub_add_cancel hk))
  continuous_toFun := (Tail.continuous_map _).subtype_mk _
  continuous_invFun := (Tail.continuous_map _).subtype_mk _

theorem shift_up (n : ℕ) (U : Tail) :
    (shift^[n] U).val = U.val.map (fun k => k+n) := by
  induction n with
  | zero => exact (Ultrafilter.map_id U.val).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[n] U).val.map (fun k => k+1) = _
    rw [ih, Ultrafilter.map_map]
    rfl

theorem shift_down (n : ℕ) (U : Tail) :
    (shift.symm^[n] U).val = U.val.map (fun k => k-n) := by
  induction n with
  | zero => exact (Ultrafilter.map_id U.val).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shift.symm^[n] U).val.map (fun k => k-1) = _
    rw [ih, Ultrafilter.map_map]
    simp only [Function.comp_def, Nat.sub_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return
