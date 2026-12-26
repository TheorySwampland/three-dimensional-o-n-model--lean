module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Shift

/-! Identification of the shifted product at zero shift with the signed polynomial, in the
lattice units of `Circle.word`. This includes the parity argument for the phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Filter MeasureTheory Finset Selector.Circle
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)
open Tensor (corner)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f : Fin n → Fin N → ℝ} {p : Fin n → Space} {s A D : Finset (Fin n)}

open Polynomial

theorem phase_real {m : ℕ} (h : Even m) : (phase m : ℂ) = Complex.I ^ m := by
  obtain ⟨k, hk⟩ := h
  rw [phase, hk, ← two_mul, pow_mul, Complex.I_sq, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp,
    ← Complex.ofReal_pow, Complex.ofReal_re]

theorem normalize {u b : ℝ} (hu : 0 < u) (hb : 0 < b)
    {l a m k : ℕ} (hs : a + m = l + k) (w : ℝ) (t : ℂ) :
    (Complex.I ^ l / u ^ l) * ((-Complex.I * t * (↑(u / b : ℝ) : ℂ)) ^ m *
      ((0 : ℂ) - Complex.I * (↑(w / u : ℝ) : ℂ)) ^ k) =
      (-1 : ℂ) ^ m * ((-(w : ℂ)) ^ k * Complex.I ^ (l + m + k)) *
        (1 / ((u : ℂ) ^ a * (b : ℂ) ^ m)) * t ^ m := by
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hpow : (u : ℂ) ^ a * u ^ m = (u : ℂ) ^ l * u ^ k := by rw [← pow_add, hs, pow_add]
  push_cast
  rw [zero_sub, ← neg_mul, show -Complex.I = (-1 : ℂ) * Complex.I by ring,
    show -(w : ℂ) = (-1 : ℂ) * w by ring]
  simp only [mul_pow, div_pow, pow_add]
  field_simp
  ring_nf
  linear_combination (t ^ m * (w : ℂ) ^ k) * hpow

theorem phase_read (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (f : Fin n → Fin N → ℝ)
    (x : Fin n → Site) {T : Finset (Fin n)} (hs : Disjoint s T) (D : Finset (Fin n)) :
    (phase (s.card + D.card + T.card) : ℂ) * (read ν (fun k => null i (f k)) x (s ∪ T) D).re =
      Complex.I ^ (s.card + D.card + T.card) * read ν (fun k => null i (f k)) x (s ∪ T) D := by
  rw [read_real h hij]
  rcases Nat.even_or_odd (s.card + D.card + T.card) with he | he
  · rw [phase_real he]
  · rw [read_odd h hij _ _ (by rw [card_union_of_disjoint hs, add_right_comm]; exact he),
      mul_zero, mul_zero]

/-- The factor converting a magnetic label into a double label. -/
def magnetic (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  √(axial i j ν R) / √2

theorem magnetic_pos (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) :
    0 < magnetic i j ν R :=
  div_pos (Real.sqrt_pos.mpr ((Growth.profile h hij).pos R)) (Real.sqrt_pos.mpr two_pos)

theorem normalized_read (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (R : ℕ) {T : Finset (Fin n)}
    (hs : Disjoint s T) (hd : D ⊆ s) (w : ℝ) (t : ℂ) :
    Complex.I ^ s.card / (magnetic i j ν R : ℂ) ^ s.card *
        (((-Complex.I * t * (↑(magnetic i j ν R / double i j ν R : ℝ) : ℂ)) ^ D.card *
          ((0 : ℂ) - Complex.I * (↑(w / magnetic i j ν R : ℝ) : ℂ)) ^ T.card) *
            shifted_read i ν f x 0 s D T) =
      ((-1) ^ D.card *
        ((((-w) ^ T.card * phase (s.card + D.card + T.card)) *
          word i j ν R f x (s ∪ T) D : ℝ) : ℂ)) * t ^ D.card := by
  have h1 : ((s ∪ T) \ D).card + D.card = s.card + T.card := by
    rw [card_sdiff_add_card_eq_card (hd.trans subset_union_left), card_union_of_disjoint hs]
  have h2 := normalize (magnetic_pos h hij R) ((Growth.profile h hij).double_pos R) h1 w t
  rw [← mul_assoc, h2, shifted_read_zero _ _ _ _ _ hs, word]
  rw [← magnetic]
  push_cast
  linear_combination ((-1 : ℂ) ^ D.card * (-(w : ℂ)) ^ T.card * (1 /
    ((magnetic i j ν R : ℂ) ^ ((s ∪ T) \ D).card * (double i j ν R : ℂ) ^ D.card)) *
    t ^ D.card) * (phase_read h hij f x hs D).symm

theorem shifted_optional (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (R : ℕ) (hs : Disjoint s A) (w : ℝ) (t : ℂ) :
    Complex.I ^ s.card / (magnetic i j ν R : ℂ) ^ s.card *
      shifted i ν f x A s (magnetic i j ν R / double i j ν R) (w / magnetic i j ν R) 0 t =
        aeval t (optional s (term i j ν R f x A s w)) := by
  rw [shifted_expand, mul_sum, optional, map_sum]
  refine sum_congr rfl fun D hD => ?_
  rw [mul_sum, map_mul, map_pow, aeval_X, aeval_C, term, transform]
  rw [Complex.ofReal_zero, map_mul, map_pow, map_neg, map_one, map_sum, mul_sum, sum_mul]
  exact sum_congr rfl fun T hT =>
    normalized_read h hij f x R (hs.mono_right (mem_powerset.mp hT)) (mem_powerset.mp hD) w t

theorem optional_stable (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1)
    (x : Fin n → Site) (R : ℕ) (hs : Disjoint s A) (w : ℝ)
    (h0 : term i j ν R f x A s w ∅ ≠ 0) {t : ℂ} (ht : 0 < t.im) :
    aeval t (optional s (term i j ν R f x A s w)) ≠ 0 := by
  have hu := magnetic_pos h hij R
  have hc := div_pos hu ((Growth.profile h hij).double_pos R)
  have hu' : (magnetic i j ν R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [← shifted_optional h hij f x R hs w t]
  refine mul_ne_zero (div_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ hu'))
    (shifted_stable h hf x A s hc _ ?_ ht)
  intro hz
  have h1 := shifted_optional h hij f x R hs w 0
  rw [hz, mul_zero, aeval_def, ← eval_map, ← coeff_zero_eq_eval_zero, coeff_map,
    (optional_initial _ _).zero] at h1
  exact Complex.ofReal_ne_zero.mpr h0 h1.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
