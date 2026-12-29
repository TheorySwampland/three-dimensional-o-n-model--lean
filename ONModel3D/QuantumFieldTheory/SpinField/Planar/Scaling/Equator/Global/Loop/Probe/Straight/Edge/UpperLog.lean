module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Upper
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! A logarithmic shoulder budget also suffices on the opening π/n.
Its full growth fits within the quarter power required by the arm estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M q t D : ℝ}

private theorem turn_log (ha : turn n ∈ Ioc (0:ℝ) (1/2000000)) (hn : 0 < (n:ℝ)) :
    1 + |log (turn n)| ≤ 4 * (n:ℝ)^(1/4:ℝ) := by
  have hh := log_le_sub_one_of_pos (rpow_pos_of_pos hn (1/4))
  rw [log_rpow hn] at hh
  rw [abs_of_nonpos (log_nonpos ha.1.le (ha.2.trans (by norm_num))),
    turn,log_div pi_pos.ne' hn.ne']
  linarith only [hh,log_nonneg (by linarith only [pi_gt_three] : 1 ≤ π)]

theorem upper_log (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hD : ∀ t, Tube.reading S t ∈ Icc 0 D)
    (hsolo : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β ∈ Ioc (0:ℝ) (1/2000000), ∀ t : ℝ,
      (∫ s in Potential.band k, Side.debit S β (t+s)) ≤ C * (1 + |log β|)) : Upper S := by
  intro k
  obtain ⟨C,hC,hb⟩ := hsolo k
  have hD' := (hD 0).1.trans (hD 0).2
  let B := volume.real (Potential.band k) * (8*D)
  have hB : 0 ≤ B := mul_nonneg measureReal_nonneg (by positivity)
  refine ⟨64*C + B, 8000000, by positivity, ?_⟩
  intro n hn
  have hn' : (8000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by linarith only [hn']
  have hn₀ := zero_lt_one.trans_le hn₁
  have ha : turn n ∈ Ioc (0:ℝ) (1/2000000) := by
    refine ⟨turn_pos (by omega), (div_le_iff₀ hn₀).mpr ?_⟩
    linarith only [pi_lt_four,hn']
  have hi (t : ℝ) (j : ℕ) : IntegrableOn (fun s => 16 * Side.debit S (turn n) (t+s))
      (Potential.band j) := (Side.debit_integrable hs _ _ _).const_mul _
  have hj (j : ℕ) : IntegrableOn (fun _ => 8*D) (Potential.band j) :=
    integrableOn_const measure_Icc_lt_top.ne
  refine ⟨fun t => 16 * Side.debit S (turn n) t + 8*D,
    ((Side.debit_measurable hs _).const_mul _).add_const _,
    fun t => add_nonneg (mul_nonneg (by norm_num) (Side.debit_nonneg hs hf he _ _))
      (by positivity), fun t j => (hi t j).add (hj j), ?_,
    fun q t _ => flow_upper hs hf he hD (by omega) ha q t⟩
  intro t
  rw [integral_add (hi t k) (hj k), integral_const_mul, setIntegral_const, smul_eq_mul]
  have hu := (hb _ ha t).trans (mul_le_mul_of_nonneg_left (turn_log ha hn₀) hC)
  have hv := le_mul_of_one_le_right hB (one_le_rpow hn₁ (by norm_num : (0:ℝ) ≤ 1/4))
  change _ + B ≤ _
  linarith only [hu,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
