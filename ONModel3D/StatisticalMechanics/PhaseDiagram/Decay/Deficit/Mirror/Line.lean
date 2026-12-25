module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Offset
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Separated
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Kernel

/-! Lifting a one-dimensional moment equation to the signed shifts of a slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open Cumulant.Model (mem_box)
open Source (Cancels moved)

variable {ι : Type*} {S : Finset ι} {t : ι → ℤ} {a : ι → ℝ} {α m : ℝ} {w : Site} {s k : ℕ}

/-- Weights on an integral line, with an optional mass at the origin. Coincident sites
are summed before the absolute value is taken. -/
def lineWeight (S : Finset ι) (t : ι → ℤ) (a : ι → ℝ) (α : ℝ) (w z : Site) : ℝ :=
  (if z = 0 then α else 0) + ∑ i ∈ S, if z = t i • w then a i else 0

theorem line_sum (hs : ∀ i ∈ S, t i • w ∈ Table.Smooth.box s) (a : ι → ℝ) (α : ℝ) (f : Site → ℝ) :
    ∑ z ∈ Table.Smooth.box s, lineWeight S t a α w z * f z =
      α * f 0 + ∑ i ∈ S, a i * f (t i • w) := by
  have h₀ : (0 : Site) ∈ Table.Smooth.box s := mem_box.2 fun c => by simp
  simp only [lineWeight, add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul, sum_ite_eq',
    ite_eq_left h₀]
  rw [sum_comm]
  exact congrArg _ (sum_congr rfl fun i hi => by rw [sum_ite_eq', ite_eq_left (hs i hi)])

theorem line_mass (hs : ∀ i ∈ S, t i • w ∈ Table.Smooth.box s) (a : ι → ℝ) (α : ℝ) :
    ∑ z ∈ Table.Smooth.box s, |lineWeight S t a α w z| ≤ |α| + ∑ i ∈ S, |a i| := by
  have h := line_sum hs (fun i => |a i|) |α| (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  refine sum_le_sum fun z _ => (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split <;> simp
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    split <;> simp

theorem line_monomial (w : Site) (u : ℤ) (e : Fin 3 → ℕ) :
    (∏ c, ((u • w : Site) c : ℝ) ^ e c) =
      (u:ℝ) ^ (∑ c, e c) * ∏ c, (w c : ℝ) ^ e c := by
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum]

theorem line_cancel (hs : ∀ i ∈ S, t i • w ∈ Table.Smooth.box s)
    (hm : |α| + ∑ i ∈ S, |a i| ≤ m)
    (hk : ∀ e : ℕ, e < k → α * (0:ℝ) ^ e + ∑ i ∈ S, a i * (t i : ℝ) ^ e = 0) :
    Cancels s k m (lineWeight S t a α w) := by
  refine ⟨(line_mass hs _ _).trans hm, fun P hP => sum_eval_zero _ _ P fun e he => ?_⟩
  have hd := (MvPolynomial.le_totalDegree he).trans_lt hP
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at hd
  rw [line_sum hs]
  have h₀ := line_monomial w 0 e
  rw [zero_smul, Int.cast_zero] at h₀
  simp only [h₀, line_monomial, ← mul_assoc, ← sum_mul, ← add_mul, hk _ hd, zero_mul]

theorem moved_line {N : ℕ+} (hs : ∀ i ∈ S, t i • w ∈ Table.Smooth.box s)
    (a : ι → ℝ) (α : ℝ) (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    moved s (lineWeight S t a α w) F σ =
      α * F σ + ∑ i ∈ S, a i * F (Cumulant.Model.move (t i • w) σ) := by
  rw [Source.moved_apply, line_sum hs]
  simp [Ratio.Trace.Shift.shift_apply]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
