module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Statement

/-! The third moment of a weighted double label under two far legs, arrival/remote.md (3),
in the units of the second charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Finset MeasureTheory
open Duration (Window window windowed two unit window_unit)
open Growth (envelope)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {a b A B C : ℝ} {R₀ : ℕ}

/-- The smoothed amplitude at a separation costs the loss. -/
theorem envelope_loss (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : IsProfile i j ν A B C R₀)
    {R d : ℕ} (hR₀ : R₀ ≤ R) (hR : 1 ≤ R) (hd : 1 ≤ d) (hdR : d ≤ 4 * R) :
    envelope i j ν (5 / 4) d ≤ C * loss R d * double i j ν R := by
  have h1 := Growth.envelope_scale (i := i) (j := j) (ν := ν) (ρ := 5 / 4) hd hdR
  have h2 := (p.record (4 * R) (by omega)).2
  have h3 : double i j ν (4 * R) ≤ double i j ν R := Current.double_antitone h hij (by omega)
  have h4 := loss_nonneg R d
  have e : (((4 * R : ℕ) : ℝ) / d) ^ (5 / 4 : ℝ) = loss R d := by rw [loss]; push_cast; rfl
  rw [e] at h1
  calc _ ≤ loss R d * (C * double i j ν (4 * R)) := h1.trans (mul_le_mul_of_nonneg_left h2 h4)
    _ ≤ loss R d * (C * double i j ν R) := by have := p.pos.2.2; gcongr
    _ = _ := by ring

/-- The neutral part of the third moment. -/
def cubic (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (v : Site → ℝ)
    (f g : Window) : ℝ :=
  ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R, v x * v y * v q *
    windowed i j ν {unit x, unit x, f, g} {unit y, unit y, unit q, unit q}

/-- The neutral part for bounded weights. -/
theorem cubic_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : IsProfile i j ν A B C R₀)
    (ha : 0 < a) : ∃ K : ℝ, 0 < K ∧ ∀ (R S : ℕ), 0 < S → R₀ ≤ R → 1 ≤ R →
      512 * (R:ℝ) ≤ a * S → ∀ f g : Window, IsRemote a b S f → IsRemote a b S g →
        ∀ (v : Site → ℝ) (V : ℝ), (∀ x, 0 ≤ v x ∧ v x ≤ V / (R:ℝ) ^ 3) →
          cubic i j ν R v f g ≤ K * V ^ 3 * R / S ^ 2 * double i j ν R ^ 3 * (total f * total g) := by
  obtain ⟨K, hK, ht⟩ := third_table (a := a) (b := b) h hij p ha
  obtain ⟨T, hT, hs⟩ := loss_sum
  obtain ⟨-, -, hC⟩ := p.pos
  refine ⟨K * C ^ 3 * T, by positivity, fun R S hS hR₀ hR1 hR f g hf hg v V hv => ?_⟩
  have hS' : (0:ℝ) < S := Nat.cast_pos.mpr hS
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hF := mul_pos hf.total_pos hg.total_pos
  have hV : 0 ≤ V / (R:ℝ) ^ 3 := (hv 0).1.trans (hv 0).2
  have hd : 0 ≤ double i j ν R := Real.sqrt_nonneg _
  have key (x y q : Site) (hx : x ∈ box R) (hy : y ∈ box R) (hq : q ∈ box R) :
      v x * v y * v q * windowed i j ν {unit x, unit x, f, g} {unit y, unit y, unit q, unit q} ≤
        (V / (R:ℝ) ^ 3) ^ 3 * (K * R / S ^ 2 * (C * double i j ν R) ^ 3 * (total f * total g)) *
          ∏ k, loss R (gap ![x, y, q] k) := by
    have hbox (k : Fin 3) : ![x, y, q] k ∈ box R := by fin_cases k <;> assumption
    have h1 := ht R S hS hR₀ hR1 hR f g hf hg ![x, y, q] hbox
    have hgap (k : Fin 3) : gap ![x, y, q] k ≤ 4 * R := by
      refine max_le (by omega) ((min_le_left _ _).trans ?_)
      have h2 := QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius_le.mpr
        (sub_mem_box (hbox k) (hbox (k + 1)))
      omega
    have h2 : ∏ k, envelope i j ν (5 / 4) (gap ![x, y, q] k) ≤
        (C * double i j ν R) ^ 3 * ∏ k, loss R (gap ![x, y, q] k) := by
      have hg1 (k : Fin 3) : 1 ≤ gap ![x, y, q] k := le_max_left _ _
      have e (k : Fin 3) := envelope_loss h hij p hR₀ hR1 (hg1 k) (hgap k)
      have n (k : Fin 3) := ((Growth.profile h hij).envelope_pos (ρ := 5 / 4) (hg1 k)).le
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      refine (mul_le_mul (mul_le_mul (e 0) (e 1) (n 1) ((n 0).trans (e 0))) (e 2) (n 2)
        (mul_nonneg ((n 0).trans (e 0)) ((n 1).trans (e 1)))).trans_eq ?_
      ring
    have h3 : v x * v y * v q ≤ (V / (R:ℝ) ^ 3) ^ 3 := by
      rw [pow_succ, sq]
      exact mul_le_mul (mul_le_mul (hv x).2 (hv y).2 (hv y).1 hV) (hv q).2 (hv q).1 (by positivity)
    have h4 : windowed i j ν {unit x, unit x, f, g} {unit y, unit y, unit q, unit q} ≤
        K * R / S ^ 2 * ((C * double i j ν R) ^ 3 * ∏ k, loss R (gap ![x, y, q] k)) *
          (total f * total g) :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hF.le)
    have h5 : 0 ≤ ∏ k, loss R (gap ![x, y, q] k) := prod_nonneg fun k _ => loss_nonneg _ _
    refine (mul_le_mul h3 h4 ?_ (by positivity)).trans_eq (by ring)
    exact Duration.windowed_nonneg h hij
      (by simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, forall_eq_or_imp,
            forall_eq]
          exact ⟨Duration.unit_nonneg x, Duration.unit_nonneg x, hf.nonneg, hg.nonneg⟩)
      (by simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, forall_eq_or_imp,
            forall_eq]
          exact ⟨Duration.unit_nonneg y, Duration.unit_nonneg y, Duration.unit_nonneg q,
            Duration.unit_nonneg q⟩)
  have h1 := sum_le_sum fun x hx => sum_le_sum fun y hy => sum_le_sum fun q hq => key x y q hx hy hq
  refine h1.trans ?_
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hs R hR1) (by positivity)).trans (le_of_eq ?_)
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
