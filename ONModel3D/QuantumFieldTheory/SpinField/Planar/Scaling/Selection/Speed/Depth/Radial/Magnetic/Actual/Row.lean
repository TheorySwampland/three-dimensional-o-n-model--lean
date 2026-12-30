module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Approach

/-! Express a local series of normalized word laws in detector
coordinates. A second detector reads the next increment. On signed
inputs the law series is multiplied by the incoming total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Reference Meet Meet.Posterior Meet.Coupling Layer.Word

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}

/-- Positive degrees are variations of a probability law. -/
structure Row (B : Reading.Tests A E) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  terms : FormalMultilinearSeries ℝ X (E →L[ℝ] ℝ)
  zero : terms 0 = 0
  unit : ∀ k v, terms (k+1) v B.one = 0

namespace Row

variable (r : Row B X) (u : E →L[ℝ] ℝ) (D : Detector A X)

def forward : FormalMultilinearSeries ℝ X X :=
  (B.cylinders.operator D).compFormalMultilinearSeries r.terms

theorem forward_zero : r.forward D 0 = 0 := by
  ext v
  rw [forward,ContinuousLinearMap.compFormalMultilinearSeries_apply',r.zero,
    _root_.zero_apply,map_zero]
  rfl

theorem forward_first : first (r.forward D) = (B.cylinders.operator D).comp (first r.terms) := rfl

def law : FormalMultilinearSeries ℝ X (E →L[ℝ] ℝ) :=
  constFormalMultilinearSeries ℝ X u + r.terms

theorem law_zero (v : Fin 0 → X) : r.law u 0 v = u := by
  rw [law,FormalMultilinearSeries.add_apply,r.zero,add_zero]
  rfl

theorem law_succ (k : ℕ) : r.law u (k+1) = r.terms (k+1) := by
  rw [law,FormalMultilinearSeries.add_apply,constFormalMultilinearSeries_apply_succ,zero_add]

def project {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : F →L[ℝ] ℝ) (t : FormalMultilinearSeries ℝ X F) : Transform X F :=
  (StrongDual.smulRightL ℝ F F m).compFormalMultilinearSeries t

def posterior : Transform X (E →L[ℝ] ℝ) :=
  project B.mass (r.law u)

def backward : Transform X E :=
  ((StrongDual.smulRightL ℝ E E).flip B.one).compFormalMultilinearSeries (r.law u)

theorem posterior_apply (k : ℕ) (v : Fin k → X) (d : E →L[ℝ] ℝ) :
    r.posterior u k v d = d B.one • r.law u k v := rfl

theorem transpose (k : ℕ) (v : Fin k → X) (d : E →L[ℝ] ℝ) (f : E) :
    r.posterior u k v d f = d (r.backward u k v f) := by
  change d B.one * r.law u k v f = d (r.law u k v f • B.one)
  rw [map_smul,smul_eq_mul,mul_comm]

theorem baseline_apply (d : E →L[ℝ] ℝ) : baseline (r.posterior u) d = d B.one • u := by
  rw [baseline,posterior_apply,law_zero]

theorem restricted_zero {v : E →L[ℝ] ℝ} (hv : v B.one = 1) :
    (baseline (r.posterior u)).comp (remove B.mass v) = 0 := by
  apply ContinuousLinearMap.ext
  intro d
  rw [ContinuousLinearMap.comp_apply,baseline_apply]
  have he : remove B.mass v d B.one = 0 := remove_zero (m := B.mass) hv d
  rw [he,zero_smul]
  rfl

theorem feedback_eq {v : E →L[ℝ] ℝ} (hv : v B.one = 1) :
    feedback (r.posterior u) v = first r.terms := by
  apply ContinuousLinearMap.ext
  intro x
  change r.posterior u (0+1) (fun _ => x) v = _
  rw [posterior_apply,law_succ,hv,one_smul]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {z : ℕ → ℤ → Letters A}

def base (Q : ∀ s i, Reading.Sample B (z s i)) (R : ℕ → ℤ → Row B X)
    (D : Detector A X) : Base ℕ X (E →L[ℝ] ℝ) where
  law := Reading.laws Q
  forward s i := (R s i).forward D
  posterior s i := (R s i).posterior (Q s i).law
  centered s i := (R s i).forward_zero D
  exact s i := by
    rw [baseline_apply,Reading.laws,Reading.laws,(Q s (i+1)).law_one,one_smul]

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end
