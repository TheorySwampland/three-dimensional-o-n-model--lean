module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Average
import Mathlib.Analysis.SpecificLimits.Basic

/-! The past and future of a reconnected trajectory can begin with different
finite strings of arrows. Only the matching tails enter the time average. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter
open scoped Topology

variable {α β : Type*} {f : α → α} {g : α → ℝ} {x : α} {r : ℝ}

/-- Discarding a fixed number of readings preserves convergence to a given value.
No uniform bound on the discarded readings is needed. -/
theorem tendsto_birkhoffAverage_shift_iff (k : ℕ) :
    Tendsto (birkhoffAverage ℝ f g · (f^[k] x)) atTop (𝓝 r) ↔
      Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 r) := by
  have hstart : Tendsto (fun n : ℕ => ((n + k : ℕ) : ℝ)⁻¹ * birkhoffSum f g k x)
      atTop (𝓝 0) := by
    simpa only [div_eq_inv_mul] using (tendsto_add_atTop_iff_nat k).mpr
      (tendsto_const_div_atTop_nhds_zero_nat (birkhoffSum f g k x))
  have hscale : Tendsto (fun n : ℕ => (n : ℝ) / ((n + k : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add] using tendsto_natCast_div_add_atTop (k : ℝ)
  have he : ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ f g (n + k) x =
      ((n + k : ℕ) : ℝ)⁻¹ * birkhoffSum f g k x +
        (n : ℝ) / ((n + k : ℕ) : ℝ) * birkhoffAverage ℝ f g n (f^[k] x) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp only [birkhoffAverage,smul_eq_mul]
    rw [Nat.add_comm n k,birkhoffSum_add_right_apply,mul_add,div_eq_inv_mul,
      mul_assoc,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]
  constructor
  · intro h
    have ht := hstart.add (hscale.mul h)
    rw [zero_add,one_mul] at ht
    exact (tendsto_add_atTop_iff_nat k).mp (ht.congr' (he.mono fun _ hn => hn.symm))
  · intro h
    have ht := (((tendsto_add_atTop_iff_nat k).mpr h).sub hstart).div hscale one_ne_zero
    rw [sub_zero,div_one] at ht
    refine ht.congr' ?_
    filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
    simp only [Pi.div_apply]
    rw [hn,add_sub_cancel_left,mul_div_cancel_left₀ _ (by positivity)]

variable {p : β → β} {q : β → ℝ} {y : β} {a b : ℕ}

/-- Match the readings after possibly different offsets on the two trajectories. -/
theorem tendsto_birkhoffAverage_of_tail
    (ht : ∀ᶠ n : ℕ in atTop, g (f^[n + a] x) = q (p^[n + b] y))
    (hx : Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 r)) :
    Tendsto (birkhoffAverage ℝ p q · y) atTop (𝓝 r) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp ht
  have he (i : ℕ) : g (f^[i] (f^[k + a] x)) = q (p^[i] (p^[k + b] y)) := by
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
      ← Nat.add_assoc,← Nat.add_assoc]
    exact hk (i + k) (Nat.le_add_left _ _)
  apply (tendsto_birkhoffAverage_shift_iff (k + b)).mp
  refine ((tendsto_birkhoffAverage_shift_iff (k + a)).mpr hx).congr' ?_
  refine Eventually.of_forall fun n => ?_
  simp only [birkhoffAverage,birkhoffSum,he]

/-- On reversing an infinite line the new forward readings are negatives of
the old backward readings, with a possible change of root. -/
theorem tendsto_birkhoffAverage_of_neg_tail
    (ht : ∀ᶠ n : ℕ in atTop, -g (f^[n + a] x) = q (p^[n + b] y))
    (hx : Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 r)) :
    Tendsto (birkhoffAverage ℝ p q · y) atTop (𝓝 (-r)) := by
  apply tendsto_birkhoffAverage_of_tail (g := -g) (f := f) (x := x) (a := a) (b := b) ht
  simpa only [birkhoffAverage_neg_apply] using hx.neg

/-- A trajectory with a common limit in both directions identifies the
limiting readings on the two half-lines joined by the finite modification. -/
theorem eq_of_spliced_birkhoffAverage [MeasurableSpace α] {e : α ≃ᵐ α}
    {z w : α} {s t : ℝ} {c d : ℕ}
    (hpast : ∀ᶠ n : ℕ in atTop, g (e.symm^[n + a] x) = g (e.symm^[n + b] w))
    (hfuture : ∀ᶠ n : ℕ in atTop, g (e^[n + c] z) = g (e^[n + d] w))
    (hx : Tendsto (birkhoffAverage ℝ e.symm g · x) atTop (𝓝 r))
    (hz : Tendsto (birkhoffAverage ℝ e g · z) atTop (𝓝 s))
    (hw : Tendsto (birkhoffAverage ℝ e g · w) atTop (𝓝 t) ∧
      Tendsto (birkhoffAverage ℝ e.symm g · w) atTop (𝓝 t)) : r = s :=
  (tendsto_nhds_unique (tendsto_birkhoffAverage_of_tail hpast hx) hw.2).trans
    (tendsto_nhds_unique hw.1 (tendsto_birkhoffAverage_of_tail hfuture hz))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
