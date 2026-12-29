module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Dual.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Transpose
import Mathlib.Tactic.Ring

/-! The first variation of one actual reverse step. Both integrals
are taken in their own finite laws, with the same upstream weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation

open UniqueCFT.Report Meet.Taylor Meet.Coefficient

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {r h M : ℝ} {k J : ℕ}

theorem covariance (q : Law Ω) (K : Ω → Law Γ) (L f : Ω → ℝ) :
    feedback q K L f = q.mean (fun x => f x * L x) -
      q.mean (fun x => (K x).mean (fun y => (q.posterior K y).mean f) * L x) := by
  rw [feedback_apply,Law.mean_sub,q.posterior_average,
    q.disintegrate K L (fun y => (q.posterior K y).mean f)]
  exact congrArg (fun t => q.mean (fun x => f x * L x) - q.mean t)
    (funext fun _ => mul_comm _ _)

theorem reverse (p q : Law Ω) (K : Ω → Law Γ) (f : Ω → ℝ)
    (hr : (k:ℝ).HolderConjugate r) (hJ : k ≤ J) (hh : 0 < h)
    (hm : moment q (logChange p q) (2*J) ≤ 2*h^(2*J))
    (hf : q.mean (fun x => |f x|^r) ≤ 2) (hb : ∀ x, |f x| ≤ M) :
    let g := fun y => (q.posterior K y).mean f
    |(p.mean f - q.mean f) - ((p.bind K).mean g - (q.bind K).mean g) -
      feedback q K (logChange p q) f| ≤ 120*h^2 + 12*M*h^(2*J) := by
  intro g
  let u := fun x => (K x).mean g
  have hu : ∀ x, |u x| ≤ M := fun x =>
    (K x).abs_mean_bound fun y => (q.posterior K y).abs_mean_bound hb
  have hf' := linear p q f hr hJ hh hm hf hb
  have hu' := linear p q u hr hJ hh hm ((pre_rpow q K f hr.symm.lt.le).trans hf) hu
  rw [p.bind_mean,q.bind_mean,covariance,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hf' hu').trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation
