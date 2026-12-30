module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Normalize the finite-depth magnetic words by their graph weights.
A reserve in the decay of the marks leaves the entire positive width
available for the high-complexity tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

open Filter Network Meet.Weight
open scoped Topology
open Finset Real
open Critical NonGaussian
open Selection.Path (origin)

variable {κ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {β δ C H : ℝ} {A : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}

abbrev chart (F : Flow.Frame κ) := space F.size F.size_nonneg F.measurable_tone

def load (F : Flow.Frame κ) (β : ℝ) (t : F.Tone) :=
  Flow.load F.ratio.val F.cost β t.val.val

theorem load_pos (F : Flow.Frame κ) (β : ℝ) (t : F.Tone) : 0 < load F β t :=
  Flow.load_pos F.ratio.property F.cost_pos _ _

theorem measurable_load (F : Flow.Frame κ) (β : ℝ) : Measurable (load F β) :=
  (Flow.measurable_load _ _).comp (measurable_const.prodMk
    (measurable_subtypeVal.comp measurable_subtypeVal))

/-- Unweighted estimate with one loss per branch and one gain per mark. -/
def price (F : Flow.Frame κ) (C q : ℝ) (t : F.Tone) :=
  C^t.val.val.1 * q^(Flow.count t.val.val.2)

theorem price_le {q : ℝ} (hC : 0 ≤ C) (hC' : C ≤ F.cost) (hq : 0 ≤ q)
    (hq' : q ≤ Flow.markPrice F.ratio.val) (t : F.Tone) :
    price F C q t ≤ load F 0 t := by
  rw [load,Flow.load,zero_mul,exp_zero,mul_one]
  exact mul_le_mul (pow_le_pow_left₀ hC hC' _) (pow_le_pow_left₀ hq hq' _)
    (pow_nonneg hq _) (pow_nonneg F.cost_pos.le _)

theorem cubic_price (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : C ≤ F.cost)
    (h : F.ratio.val^(-(3+4*δ)) ≤ Flow.markPrice F.ratio.val) (t : F.Tone) :
    price F C (F.ratio.val^(-(3+5*δ))) t ≤ load F 0 t :=
  price_le hC hC' (Real.rpow_nonneg F.ratio.property.le _)
    ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ F.period_gt.le)
      (by linarith only [hδ] : -(3+5*δ) ≤ -(3+4*δ))).trans h) t

theorem load_eq (F : Flow.Frame κ) (β : ℝ) (t : F.Tone) :
    load F β t = load F 0 t * exp (β * F.size t) := by
  rw [load,load,Flow.load,Flow.load,zero_mul,exp_zero,mul_one]
  rfl

theorem count_le (t : F.Tone) : (Flow.count t.val.val.2 : ℝ) ≤ F.size t := by
  let x := t.val.val.2
  have hg : 0 ≤ Flow.gaps x (Flow.breadth F.ratio.val x) := Volume.nonneg _ _ _
  have hc : (0 : ℝ) ≤ Fintype.card (Fin t.val.val.1) := Nat.cast_nonneg _
  change _ ≤ Flow.expense F.ratio.val x
  rw [Flow.expense]
  linarith only [mul_nonneg (Flow.gapRate_pos F.ratio.val).le hg,hc]

theorem inverse_bound (hC : 1 ≤ F.cost) (hβ : 0 ≤ β) (t : F.Tone) :
    (load F β t)⁻¹ ≤ exp (|log (Flow.markPrice F.ratio.val)| * F.size t) := by
  let q := Flow.markPrice F.ratio.val
  let m := Flow.count t.val.val.2
  have hq : 0 < q := Flow.markPrice_pos F.ratio.property
  have hl : q^m ≤ load F β t := by
    rw [load_eq]
    refine le_trans ?_ (le_mul_of_one_le_right (load_pos F 0 t).le
      (one_le_exp (mul_nonneg hβ (F.size_nonneg t))))
    rw [load,Flow.load,zero_mul,exp_zero,mul_one]
    exact le_mul_of_one_le_left (pow_nonneg hq.le _) (one_le_pow₀ hC)
  refine (inv_anti₀ (pow_pos hq m) hl).trans ?_
  rw [← exp_log (pow_pos hq m),← exp_neg,log_pow,exp_le_exp,← mul_neg,mul_comm]
  exact mul_le_mul (neg_le_abs _) (count_le t) (Nat.cast_nonneg _) (abs_nonneg _)

theorem normalize_le {t : F.Tone} {x : X} {M : ℝ}
    (h : ‖x‖ ≤ M * load F 0 t) (β : ℝ) :
    ‖(load F β t)⁻¹ • x‖ ≤ M * exp (-(β * F.size t)) := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (load_pos F β t)).le]
  refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr (load_pos F β t)).le).trans_eq ?_
  have hh := load_pos F 0 t
  rw [load_eq F β,exp_neg]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer
end
