module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Point.Plate
import Mathlib.Tactic.Positivity

/-! Given any prescribed error, a fixed ratio of scales suffices to
force a second layer hit. The neighborhood required to be intact
is chosen before the error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open Filter MeasureTheory NonGaussian.Bridge
open Current.Twist.Row.Aperture.Time (graph clear_small)
open Thermal.Length
open scoped ENNReal

variable {N L t r l : ℕ} {a b : ↥(box N)} {w : Site} {q : ↥(box N) → ℝ}
    {C D ε η : ℝ}

private theorem compare (hl : 3 ≤ L) (hq : Linear.Clear q w (L*r))
    (ht : 1 ≤ t) (htr : t ≤ r) (hc : 0 < C) (hd : 0 < D)
    (hη : 0 < η) (he : 0 < ε) (he' : 4*C*ε ≤ η^2)
    (hu : 441*D^2*unit t ≤ 4*ε^2*unit r)
    (hj : (sample q a b (touch w l)).toReal ^ 2 * unit r ≤
      C * response (graph N) q a b * Chain.see (graph N) q a b (large q w r))
    (hv : Chain.see (graph N) q a b (fun p => large q w r p ^ 2) ≤
      D * unit r * Chain.see (graph N) q a b (large q w r))
    (ha : Chain.see (graph N) q a b (small q w r t) ≤
      441*D^2*(t:ℝ)^2 * unit t * unit r * response (graph N) q a b) :
    sample q a b (touch w l) ≤ ENNReal.ofReal η * ENNReal.ofReal (response (graph N) q a b) +
      ENNReal.ofReal (C*D/η) * sample q a b (tight (w 0) t)ᶜ := by
  have hfinite (E : Set (Finset ↥(box N))) : sample q a b E ≠ ⊤ := by
    rw [sample_law]
    have := Marked.law_finite (graph N) a b hq.nonneg
    exact measure_ne_top _ _
  have hg := unit_pos (ht.trans htr)
  have hp := separate hl hq htr hd he a b
  have hu' := absorb hd he (by positivity : 0 < (t:ℝ)^2) hg
    (response_nonneg ..) ENNReal.toReal_nonneg hu hp hv ha
  have h := ENNReal.ofReal_le_ofReal
    (weak_hit hc hd hη hg (response_nonneg ..) ENNReal.toReal_nonneg hj he' hu')
  rwa [ENNReal.ofReal_toReal (hfinite _),
    ENNReal.ofReal_add (mul_nonneg hη.le (response_nonneg ..))
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hη.le,ENNReal.ofReal_mul (show 0 ≤ C*D/η by positivity),
    ENNReal.ofReal_toReal (hfinite _)] at h

theorem local_hit :
    ∃ L : ℕ, 12 ≤ L ∧ ∀ η : ℝ, 0 < η →
      ∃ k : ℕ, ∃ K > (0:ℝ), ∀ᶠ i : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        ∀ q w, Linear.Clear (N := N) q w (L*2^(i+k+3)) → ∀ a b : ↥(box N),
        (↑(100*2^(i+k):ℕ):ℝ) ≤ ‖a.val-b.val‖ →
        sample q a b (touch w (2^(i+k))) ≤
          ENNReal.ofReal η * ENNReal.ofReal (response (graph N) q a b) +
            ENNReal.ofReal K * sample q a b (tight (w 0) (2^i))ᶜ := by
  obtain ⟨L,hL,D,hd,ht⟩ := total
  obtain ⟨M,_,C,hc,hj⟩ := hit_plate
  refine ⟨max L M,hL.trans (le_max_left ..),fun η hη => ?_⟩
  let ε := η^2/(4*C)
  have he : 0 < ε := by unfold ε; positivity
  have he' : 4*C*ε ≤ η^2 := le_of_eq (mul_div_cancel₀ _ (by positivity))
  obtain ⟨k,hk⟩ := Sheet.choose (show 0 < 4*ε^2/(441*D^2) by positivity)
  refine ⟨k,C*D/η,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat k).eventually hj] with i hi
  filter_upwards [hi] with N hN
  intro q w hq a b hab
  have hlo : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have htr : 2^i ≤ (2:ℕ)^(i+k+3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : 441*D^2*unit (2^i) ≤ 4*ε^2*unit (2^(i+k+3)) := by
    refine (mul_le_mul_of_nonneg_left (hk i) (by positivity : 0 ≤ 441*D^2)).trans_eq ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  have hm := hN q w (clear_small hq (Nat.mul_le_mul_right _ (le_max_right ..))) a b hab
  obtain ⟨hv,ha⟩ := ht _ _ hlo htr N w q
    (clear_small hq (Nat.mul_le_mul_right _ (le_max_left ..))) a b
  exact compare (L := max L M) (by omega) hq hlo htr hc hd hη he he' hu hm hv ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
