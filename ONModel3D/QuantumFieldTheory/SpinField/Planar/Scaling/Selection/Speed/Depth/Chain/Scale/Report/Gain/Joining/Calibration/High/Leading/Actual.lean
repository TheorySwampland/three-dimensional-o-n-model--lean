module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Vacuum

/-! A rank-three band and the two-point law imply the required
first-colour expansion at any long period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Network Network.Flow Filter Stress
open Critical (Spacing)
open Critical.Interaction (Kernel UnitTwoPoint)
open Spherical (Data Hall Smooth)
open Stress.Insertion.Radial (Band)
open Letter.Period.Magnetic
open Mark (Space moment)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {Q : FieldLaw 2} {K : Kernel 2} {δ p : ℝ} {B : Spacing}
    {L : Space ℝ →ₗ[ℝ] ℝ}

theorem vacuum (s : Data Q K δ) (hL : Mark.Agrees L K δ) : moment L blank = 1 := by
  rw [value_word hL ⟨exterior_blank.1,exterior_blank.2.1⟩,Mark.encode_word]
  let _ : IsEmpty (Fin blank.1) := inferInstanceAs (IsEmpty (Fin 0))
  rw [Finset.prod_of_isEmpty]
  have h := Mobius.Table.value_monic (Mobius.Table.symmetric s.conformal)
    (n := 0) Fin.elim0 (x := Fin.elim0) (fun i => Fin.elim0 i)
  rw [Mobius.Table.monic,Finset.prod_of_isEmpty] at h
  exact h.trans (Inversion.empty_kernel s.moments)

theorem actual (s : Data Q K δ) (hL : Mark.Agrees L K δ) (hs : Mark.Similar L)
    (hk : Smooth K) (ht : UnitTwoPoint K δ) (h₀ : Mark.Balanced L)
    (hb : 1 < B.val) (hp : 0 < p) (hd : δ < p)
    [FiniteDimensional ℝ (Band (magneticExtension K) δ p)] (hr : Module.finrank ℝ (Band (magneticExtension K) δ p) ≤ 3)
    (hv : Mark.Dilates (moment L) B (B.val^δ)⁻¹) :
    Short.Leading (moment L) B (B.val^p) (B.val^δ)⁻¹ := by
  let z := (Pi.single 0 1 : Point 2)
  have hz : z ≠ 0 := by
    intro h
    have he := congrFun h 0
    simp [z] at he
  have hu : QFTInfra.Foundation.radius z = 1 := by
    simp [z,QFTInfra.Foundation.radius,Pi.single_apply]
  have he : 1 < B.val^p * (B.val^δ)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_lt_div (Real.rpow_pos_of_pos B.property _)).mpr
      (Real.rpow_lt_rpow_of_exponent_lt hb hd)
  refine leading hv he (Real.one_lt_rpow hb hp)
    (inv_pos.mpr (Real.rpow_pos_of_pos B.property _)) (vacuum s hL) h₀
    (fun i => leaf ((z,Frame.unit.2),i)) ?_ ?_ ?_
  · exact fun _ => ⟨fun _ => rfl,fun (i j : Fin 1) _ => Subsingleton.elim i j,fun _ => hz⟩
  · intro i j
    have hf := two hL (Mobius.Table.symmetric s.conformal) ht hz i j
    rw [hu,Real.one_rpow,Mark.phi,Mark.view_word] at hf
    exact hf
  intro I hI _
  obtain ⟨c,hc,he⟩ := kill s hb hp.le hr (placed s hL hs hk hb hI)
  exact ⟨c,hc,fun O ho => he ⟨O,ho⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
