module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Upper.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Local
public import UniqueCFT.Entropy.Inner.Polygon.Subarc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial excess on a rounded regular polygon is bounded by a
single shoulder and the strip gap, uniformly in the inradius. -/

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

theorem shoulder_point (hs : StripEntropy S M) (hf : FlipInvariant S)
    (he : ExteriorDecay S) (hn : 2 ≤ n) (q t : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (turn n / 2)) :
    4 * (n:ℝ) * (exp t)^2 * (radialWeight n θ * drop S n q t θ) ≤
      2 * sideFactor n * shoulderDensity S (turn n) t θ := by
  have ha : turn n ∈ Ioo 0 π :=
    ⟨(turn_half hn).1, (turn_half hn).2.trans_lt (half_lt_self pi_pos)⟩
  have ht : θ ∈ Icc 0 (turn n) := ⟨hθ.1.le, hθ.2.le.trans (half_le_self ha.1.le)⟩
  have hd : drop S n q t θ ≤ Shoulder.isolated S (exp t) (turn n) θ :=
    subarc_bound hs hf he (exp_pos _) ha ht le_rfl (by rw [sub_self,add_zero]) _
  have hi := Shoulder.isolated_nonneg hs he (exp_pos t) ha.1 ha.2 ht
  have hw : radialWeight n θ ≤ tan (turn n / 2) * sin θ :=
    sub_le_self _ (sub_nonneg.mpr (cos_le_one θ))
  have hp := (mul_le_mul_of_nonneg_left hd (radialWeight_nonneg_half hn
    (Ioo_subset_Icc_self hθ))).trans (mul_le_mul_of_nonneg_right hw hi)
  refine (mul_le_mul_of_nonneg_left hp (show 0 ≤ 4 * (n:ℝ) * (exp t)^2 by positivity)).trans_eq ?_
  rw [sideFactor,shoulderDensity]
  ring

theorem arc_upper (hs : StripEntropy S M) (hf : FlipInvariant S)
    (he : ExteriorDecay S) (hn : 2 ≤ n) (hb : turn n ∈ Ioc (0:ℝ) (1/2000000))
    (q t : ℝ) :
    2 * n * (exp t)^2 * (∫ θ in Ioo 0 (turn n), radialWeight n θ * drop S n q t θ) ≤
      2 * sideFactor n * (Side.debit S (turn n) t + straightLog S t / 2) := by
  have hi := integrable_drop hs n q t (turn n)
  have hu := (half_le_self hb.1.le).trans (turn_half hn).2
  rw [← integral_foldedArc hn _ hi (drop_reflect hf n q t), foldedArc,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_right hu)]
  have hj := ((integrable_radialWeight n hi).mono_set
    (Ioo_subset_Ioo_right (half_le_self hb.1.le))).const_mul (4 * n * (exp t)^2)
  have hk := (integrable_shoulderDensity hs (turn n) t).mono_set Ioo_subset_Ioc_self
  have h := integral_mono_ae hj (hk.const_mul (2 * sideFactor n))
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hθ => shoulder_point hs hf he hn q t hθ)
  rw [integral_const_mul, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo (f := shoulderDensity S (turn n) t)] at h
  rw [integral_const_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (shoulder_mass hs hf hb t)
    (mul_nonneg zero_le_two (pi_pos.le.trans (sideFactor_ge_pi hn))))

theorem flow_upper (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hD : ∀ t, Tube.reading S t ∈ Icc 0 D) (hn : 2 ≤ n)
    (hb : turn n ∈ Ioc (0:ℝ) (1/2000000)) (q t : ℝ) :
    flow S n q t ≤ 16 * Side.debit S (turn n) t + 8 * D := by
  have hx : pairLog S t ≤ D := (hD t).2
  have hh := (hD t).1.trans (hD t).2
  have hd := Side.debit_nonneg hs hf he (turn n) t
  have hu := (sideFactor_bounds hn).2
  have hv := pi_pos.le.trans (sideFactor_ge_pi hn)
  change 2 * n * (exp t)^2 * (∫ θ in Ioo 0 (turn n), radialWeight n θ * drop S n q t θ) -
    sideFactor n * (straightLog S t - pairLog S t) ≤ _
  linarith only [arc_upper hs hf he hn hb q t, mul_le_mul_of_nonneg_left hx hv,
    mul_le_mul_of_nonneg_right hu hh, mul_le_mul_of_nonneg_right hu hd]

theorem upper (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hD : ∀ t, Tube.reading S t ∈ Icc 0 D)
    (hsolo : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β ∈ Ioc (0:ℝ) (1/2000000), ∀ t : ℝ,
      (∫ s in Potential.band k, Side.debit S β (t+s)) ≤ C) : Upper S := by
  intro k
  obtain ⟨C,hC,hb⟩ := hsolo k
  have hD' := (hD 0).1.trans (hD 0).2
  let B := 16*C + volume.real (Potential.band k) * (8*D)
  have hB : 0 ≤ B := add_nonneg (by positivity) (mul_nonneg measureReal_nonneg (by positivity))
  refine ⟨B, 8000000, hB, ?_⟩
  intro n hn
  have hn' : (8000000:ℝ) ≤ n := by exact_mod_cast hn
  have ha : turn n ∈ Ioc (0:ℝ) (1/2000000) := by
    refine ⟨turn_pos (by omega), (div_le_iff₀ (show (0:ℝ) < n by linarith only [hn'])).mpr ?_⟩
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
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (hb _ ha t)
    (by norm_num : (0:ℝ) ≤ 16)) _).trans ?_
  exact le_mul_of_one_le_right hB (one_le_rpow (by linarith only [hn']) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
