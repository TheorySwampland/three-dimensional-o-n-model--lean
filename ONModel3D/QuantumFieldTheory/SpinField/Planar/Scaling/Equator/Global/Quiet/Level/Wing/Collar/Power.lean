module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Saving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose one error power for each source exponent. The same
physical mass then gives both the ordinary and the strong length
bounds throughout the interval of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set Filter Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ m σ δ : ℝ}

theorem collar_power (hs : σ < 1) :
    ∃ k : ℕ, ∀ m : ℝ, 1 ≤ m → 1/(m*m^(-σ))^k ≤ m^(-1/4:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((1/4:ℝ)/(1-σ))
  refine ⟨k,fun m hm => ?_⟩
  have hp := zero_lt_one.trans_le hm
  have he : m*m^(-σ) = m^(1-σ) := by rw [sub_eq_add_neg,rpow_add hp,rpow_one]
  rw [he,← rpow_mul_natCast hp.le,one_div,← rpow_neg hp.le]
  apply rpow_le_rpow_of_exponent_le hm
  linarith only [(div_lt_iff₀' (sub_pos.mpr hs)).mp hk]

theorem scale_window (hm : 1 ≤ m) (hs : σ ∈ Ioo (3/4:ℝ) 1)
    (hl : m^(-1/4:ℝ) ≤ 1/10^20) (hd : m^(-1/4:ℝ) ≤ δ/10^20) :
    Width (m^(-1/4:ℝ)) (m^(-σ)) δ := by
  have hp := zero_lt_one.trans_le hm
  refine ⟨⟨rpow_pos_of_pos hp _,hl⟩,by linarith only [hd],?_,?_⟩ <;>
    rw [← rpow_mul_natCast hp.le] <;>
    apply rpow_le_rpow_of_exponent_le hm <;> norm_num <;> linarith only [hs.1,hs.2]

def Enhanced (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) :=
  ∃ t u C : ℝ, Duration t ∧ u ∈ Ioc (0:ℝ) (1/10^80) ∧ 0 < C ∧
    ∀ σ ∈ Ioo (3/4:ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      ∀ w ∈ Ioc (0:ℝ) u, Tip.Total (ξ T) (planeNet G.net) t w
        (C*(m*m^(-σ))^36*min (weight w) (weight (m^(-1/4:ℝ))))

theorem uniform_saving [TopologicalSpace.SeparableSpace H]
    (h : Ready G ξ F Δ) (hn : Strong.Narrow G ξ F Δ) (hΔ : Δ < 3) :
    Enhanced G ξ F Δ := by
  obtain ⟨t,r,u,l₀,δ,C,ht,ht',hu,hC,he⟩ := h
  refine ⟨t,u,10^96*(C+1),ht,hu.small,by positivity,fun σ hs => ?_⟩
  obtain ⟨k,hk⟩ := collar_power hs.2
  have hs' : σ ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hs.1],hs.2⟩
  have hm := tendsto_rpow_atTop (show 0 < 1/(3-Δ) from one_div_pos.mpr (sub_pos.mpr hΔ))
  have hl := (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/4 by norm_num)).comp hm
  have hd := hu.small.1.trans_le hu.reserve
  filter_upwards [he σ hs',hn 48 σ (by norm_num) hs' k,
    hm.eventually (eventually_ge_atTop 1),hl.eventually_lt_const hu.small.1,
    hl.eventually_lt_const (show 0 < δ/10^20 by positivity)] with T hT hN hM hL hD
  intro m w hw
  have hM' : 1 ≤ m := hM
  have hp := zero_lt_one.trans_le hM'
  have hL' : m^(-1/4:ℝ) < u := by rw [neg_div]; exact hL
  have hD' : m^(-1/4:ℝ) < δ/10^20 := by rw [neg_div]; exact hD
  have hW := scale_window hM' hs (by linarith only [hL',hu.small.2]) hD'.le
  have hb : m^(-σ) ≤ 1 := by simpa using
    rpow_le_rpow_of_exponent_le hM' (neg_nonpos.mpr hs'.1.le)
  have hh : 1 ≤ m*m^(-σ) := by
    have hi := one_le_rpow hM' (sub_nonneg.mpr hs.2.le)
    rwa [sub_eq_add_neg,rpow_add hp,rpow_one] at hi
  have hε : 1/(m*m^(-σ))^k ∈ Icc (0:ℝ) (m^(-1/4:ℝ)) := ⟨by positivity,hk m hM'⟩
  obtain ⟨s,hs''⟩ := hT
  intro e he'
  refine (saving s hs'' ht ht' (hu.shrink hw) (hu.shrink ⟨hW.unit.1,hL'.le⟩)
    hW hε (hN _ le_rfl hb) e he').trans (ENNReal.ofReal_le_ofReal ?_)
  have hi := le_min (weight_pos (hu.shrink hw).unit).le
    (weight_pos (hu.shrink ⟨hW.unit.1,hL'.le⟩).unit).le
  apply mul_le_mul_of_nonneg_right _ hi
  linarith only [one_le_pow₀ hh (n := 36)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
