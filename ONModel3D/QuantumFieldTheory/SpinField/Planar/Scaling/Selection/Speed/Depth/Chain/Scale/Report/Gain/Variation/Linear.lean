module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Bayes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An integrated first variation with an arbitrary dual test moment.
The likelihood moment is measured in both actual laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation

open UniqueCFT.Report Meet.Taylor

variable {Ω : Type*} [Fintype Ω] {r h M : ℝ} {k J : ℕ}

theorem linear (p q : Law Ω) (f : Ω → ℝ)
    (hr : (k:ℝ).HolderConjugate r) (hJ : k ≤ J) (hh : 0 < h)
    (hm : moment q (logChange p q) (2*J) ≤ 2*h^(2*J))
    (hf : q.mean (fun x => |f x|^r) ≤ 2) (hb : ∀ x, |f x| ≤ M) :
    |p.mean f - q.mean f - q.mean (fun x => f x * logChange p q x)| ≤
      60*h^2 + 6*M*h^(2*J) := by
  let L := logChange p q
  let R (x : Ω) := (1 + Real.exp (L x)) * |L x|^(2*J)
  have hM := (abs_nonneg _).trans (hb (Classical.choice p.nonempty))
  have hu : q.mean R ≤ 2*h^(2*J) := hm
  have hs : q.mean (fun x => R x / h^(2*J)) ≤ 2 := by
    have he : q.mean (fun x => R x / h^(2*J)) = q.mean R / h^(2*J) := by
      simp only [div_eq_mul_inv, Law.mean_mul_const]
    rw [he,div_le_iff₀ (pow_pos hh _)]
    exact hu
  rw [← transport p q f,← q.mean_sub,← q.mean_sub]
  refine (q.abs_mean_le _).trans ?_
  have hpoint := q.mean_mono (fun x => point hr hJ hh (L x) (hb x))
  refine hpoint.trans ?_
  change q.mean (fun x =>
      12*h^2*(|f x|^r + 1 + R x / h^(2*J)) + 3*M*R x) ≤ _
  rw [q.mean_add,q.mean_const_mul,q.mean_const_mul,q.mean_add,q.mean_add,q.mean_const]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ 12*h^2*(2+1+2) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf le_rfl) hs) (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3*M)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation
