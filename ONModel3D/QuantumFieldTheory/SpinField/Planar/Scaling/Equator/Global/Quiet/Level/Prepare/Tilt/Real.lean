module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt.Continuous

/-! Continuity of real angular readings, with both the reading and the
angle allowed to vary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open MeasureTheory
open Recovery.Plane.Embedding (pull)

variable {Q : FieldLaw 2} (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)

theorem tilt_real_continuous (Y : Lp ℝ 2 Q.toMeasure) :
    Continuous (fun θ => Lp.compMeasurePreserving _ (ht θ) Y) := by
  let Z := (Complex.ofRealCLM.compLpL 2 Q.toMeasure) Y
  let L := Complex.reCLM.compLpL 2 Q.toMeasure
  have he : (fun θ => Lp.compMeasurePreserving _ (ht θ) Y) =
      (fun θ => L (pull (ht θ) Z)) := by
    funext θ
    apply Lp.ext
    have hz : ⇑Z =ᵐ[Q.toMeasure] fun w => (Y w : ℂ) := Complex.ofRealCLM.coeFn_compLp' _
    have hv : ⇑(pull (ht θ) Z) =ᵐ[Q.toMeasure] fun w => (Y (tiltField θ w) : ℂ) :=
      (Lp.coeFn_compMeasurePreserving _ (ht θ)).trans ((ht θ).quasiMeasurePreserving.ae_eq_comp hz)
    exact (Lp.coeFn_compMeasurePreserving Y (ht θ)).trans
      ((Complex.reCLM.coeFn_compLp' (pull (ht θ) Z)).trans
        (hv.fun_comp Complex.reCLM)).symm
  rw [he]
  exact L.continuous.comp (tilt_pull ht Z)

theorem tilt_real_joint : Continuous fun p : Lp ℝ 2 Q.toMeasure × ℝ =>
    Lp.compMeasurePreserving _ (ht p.2) p.1 :=
  continuous_prod_of_continuous_lipschitzWith _ 1 (tilt_real_continuous ht)
    fun θ => (Lp.isometry_compMeasurePreserving (ht θ)).lipschitzWith

theorem tilt_pull_joint : Continuous fun p : Lp ℂ 2 Q.toMeasure × ℝ => pull (ht p.2) p.1 :=
  continuous_prod_of_continuous_lipschitzWith _ 1 (tilt_pull ht)
    fun θ => (pull (ht θ)).isometry.lipschitzWith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
