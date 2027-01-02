module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Norm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm

/-! The actual cylinder can be read as a constant jet on a larger panel. Changing the requested moment and normalizing the test do not cost a support-dependent factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Base

open Reference Actual PowerSeries WordJet
open Meet.Taylor (table)
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier (lp_exponent)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment NormLE)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {E : Finset Site} {r t n : ℕ} {D : ℝ}

theorem weaken (hp : ∀ S z, 0 < entries p S z) (ht : 0 < t) (hr : t ≤ r)
    {f : (↥E → A) → ℝ} (hf : Moment (table p hp E) r D f) :
    Moment (table p hp E) t D f :=
  NormLE.word (lp_exponent hr (hf.expand (ht.trans_le hr))) ht hp

theorem jet (hp : ∀ S z, 0 < entries p S z) (hq : ∀ S z, 0 < entries q S z)
    (he : p = q) (k : ℕ) (hr : 0 < r) (hs : E ⊆ box n)
    {f : (↥E → A) → ℝ} (hf : Moment (table p hp E) r 1 f) :
    Ancestor.BoundedJet (table q hq (box n)) k r 1
      (fun a => C (f (project hs a))) := by
  subst q
  have hm := (Update.Ring.moment_iff hp hr _).mpr (Recover.moment hp hr hs hf)
  refine hm.dom fun a => ?_
  simp only [testNorm,radius_C,realNorm_eq,abs_abs,Function.comp_apply,le_refl]

theorem normalize (hp : ∀ S z, 0 < entries p S z) (hD : 0 < D)
    {f : (↥E → A) → ℝ} (hf : Moment (table p hp E) r D f) :
    Moment (table p hp E) r 1 (D⁻¹ • f) := by
  have h := hf.mul (g := fun _ => D⁻¹) (inv_pos.mpr hD).le
    (fun _ => (abs_of_pos (inv_pos.mpr hD)).le)
  rw [inv_mul_cancel₀ hD.ne'] at h
  exact h

theorem restore {X : Type} {k : ℕ} {c : ℝ} (L : (X → ℝ) →ₗ[ℝ] Direction)
    {f : X → ℝ} (hD : 0 < D) (h : testNorm k 1 (L (D⁻¹ • f)) ≤ c) :
    testNorm k 1 (L f) ≤ c*D := by
  rw [map_smul,smul_eq_C_mul,test_scale,abs_of_pos (inv_pos.mpr hD)] at h
  rw [mul_comm c]
  exact (inv_mul_le_iff₀ hD).mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Base
end
