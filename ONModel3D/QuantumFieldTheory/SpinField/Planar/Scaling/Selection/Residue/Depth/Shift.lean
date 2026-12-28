module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Rewind
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Lift

/-! On a stationary jet, all backward readings agree with the
original one. This does not require a full arc of stationary laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open MvPowerSeries Terminal Selection.Valuation

variable {ι : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℂ}
  {a : Terminal.Arc ι} {n : ℕ}

theorem Flat.stationary (h : Flat F) (ha : IsLocalHom a)
    (hz : ∀ i, ∀ k ≤ n, PowerSeries.coeff k (a (F i)) = 0) (p : MvPowerSeries ι ℂ)
    (j : ℕ) : ∀ k ≤ n, PowerSeries.coeff k (a (rewind F j p)) = PowerSeries.coeff k (a p) := by
  let D := (readJet n).comp a
  have := readJet_local n
  have hd : IsLocalHom D :=
    ⟨fun x hx => isUnit_of_map_unit a x (isUnit_of_map_unit (readJet n) _ hx)⟩
  have hf := hasSubst_of_constantCoeff_zero h.forward_zero
  let f : MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries ι ℂ := substAlgHom hf
  have hl : IsLocalHom f := by
    constructor
    intro r hr
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro he
    apply (hr.map constantCoeff).ne_zero
    unfold f
    rw [substAlgHom_apply]
    exact constantCoeff_subst_eq_zero hf h.forward_zero he
  have hcomp : D.comp f = D := by
    refine jet_ext ⟨fun x hx => isUnit_of_map_unit f x (isUnit_of_map_unit D _ hx)⟩
      hd (fun i => ?_)
    have hz' : D (F i) = 0 := (reduction_zero n _).mpr (hz i)
    rw [AlgHom.comp_apply, show f (X i) = _ from substAlgHom_X hf i, forward, map_add,
      hz', add_zero]
  have hb (r : MvPowerSeries ι ℂ) : D (subst (backward F) r) = D r := by
    calc
      _ = D.comp f (subst (backward F) r) := DFunLike.congr_fun hcomp.symm _
      _ = D r := by
        rw [AlgHom.comp_apply]
        unfold f
        rw [substAlgHom_apply, h.step_after_back]
  have he : D (rewind F j p) = D p := by
    unfold rewind
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', hb, ih]
  have hs : reduction n (a (rewind F j p) - a p) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr he
  intro k hk
  have ht := (reduction_zero _ _).mp hs k hk
  rw [map_sub] at ht
  exact sub_eq_zero.mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
