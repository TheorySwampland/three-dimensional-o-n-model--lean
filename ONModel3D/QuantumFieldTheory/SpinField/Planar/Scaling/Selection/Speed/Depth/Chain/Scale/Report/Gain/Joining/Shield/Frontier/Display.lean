module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Compare
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! Condition a possibly continuous sample on a finite
record. The record type may include impossible values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {Ω X Y Z A T : Type} [MeasurableSpace Ω] [Fintype X]
    {r : Ω → X} {μ : Measure Ω} {p : X → ℝ} {f : X → Y}
    {a : X → A} {g : Y → Z} {J : T → Ω → ℝ} {P : Finset (Finset T)}
    {δ q : ℝ}

structure Display (μ : Measure Ω) (r : Ω → X) (p : X → ℝ) : Prop where
  known : ∀ s : Set X, MeasurableSet (r ⁻¹' s)
  law : ∀ t : X → ℝ, (∫ ω, t (r ω) ∂μ) = ∑ x, p x * t x

def cell (r : Ω → X) (f : X → Y) (y : Y) : Set Ω := {ω | f (r ω) = y}

def slice (μ : Measure Ω) (r : Ω → X) (f : X → Y) (y : Y) : Measure Ω :=
  (μ (cell r f y))⁻¹ • μ.restrict (cell r f y)

theorem Display.nonneg (h : Display μ r p) (x : X) : 0 ≤ p x := by
  have hx := h.law (fun u => if u = x then 1 else 0)
  have ht : 0 ≤ ∑ u, p u * (if u = x then 1 else 0) :=
    (integral_nonneg fun _ => by split <;> simp).trans hx.le
  simpa only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using ht

theorem Display.measurable (h : Display μ r p) (t : X → ℝ) :
    Measurable (fun ω => t (r ω)) :=
  fun s _ => h.known (t ⁻¹' s)

theorem Display.known_cell (h : Display μ r p) (f : X → Y) (y : Y) :
    MeasurableSet (cell r f y) :=
  h.known {x | f x = y}

theorem Display.integral_cell (h : Display μ r p) (f : X → Y) (y : Y) (t : X → ℝ) :
    (∫ ω in cell r f y, t (r ω) ∂μ) = ∑ x with f x = y, p x * t x := by
  rw [← integral_indicator (h.known_cell f y)]
  have hi := h.law (fun x => if f x = y then t x else 0)
  simp only [mul_ite,mul_zero] at hi
  rw [sum_filter,← hi]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  by_cases hw : f (r ω) = y <;> simp [Set.indicator,cell,hw]

theorem Display.mass (h : Display μ r p) (f : X → Y) (y : Y) :
    μ.real (cell r f y) = Trace.mass univ p f y := by
  simpa [Trace.mass] using h.integral_cell f y (fun _ => 1)

theorem Display.slice_mean (h : Display μ r p) (f : X → Y) (y : Y) (t : Ω → ℝ) :
    (∫ ω, t ω ∂slice μ r f y) =
      (Trace.mass univ p f y)⁻¹ * ∫ ω in cell r f y, t ω ∂μ := by
  rw [slice,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← h.mass]
  rfl

theorem Display.mass_pos (h : Display μ r p) (f : X → Y) {x : X} (hx : 0 < p x) :
    0 < Trace.mass univ p f (f x) :=
  hx.trans_le (single_le_sum (f := p) (fun i _ => h.nonneg i)
    (mem_filter.mpr ⟨mem_univ _,rfl⟩))

theorem Display.slice_one (h : Display μ r p) (f : X → Y) {x : X} (hx : 0 < p x) :
    (∫ _ω, (1:ℝ) ∂slice μ r f (f x)) = 1 := by
  rw [h.slice_mean,setIntegral_const,smul_eq_mul,mul_one,h.mass,
    inv_mul_cancel₀ (h.mass_pos _ hx).ne']

theorem Display.row [Fintype A] (h : Display μ r p) (f : X → Y) (y : Y) (a : X → A)
    (t : A → ℝ) :
    (∫ ω, t (a (r ω)) ∂slice μ r f y) =
      ∑ b, Trace.conditional univ p f a y b * t b := by
  rw [h.slice_mean,h.integral_cell f y (fun x => t (a x)),sum_filter,mul_sum]
  simp only [Trace.conditional,div_eq_mul_inv,Trace.mass,sum_filter,Trace.joint,
    Prod.mk.injEq,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : f i = y
  · simp only [hi,true_and,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    ring
  simp [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
