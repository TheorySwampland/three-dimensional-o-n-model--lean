module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Sliding

/-! Uniform estimates for the actual susceptibility in each row. The
linear lower bound uses only the mass window. The absolute upper power
comes from the critical state by comparison of the two-point functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open NonGaussian.Budget
open scoped Topology

abbrev X (β : ℝ) := susceptibility (XY.freeState β)

variable {β D : ℝ} {r R i j : ℕ}

/-- A prefix of a mass window lies in the same window. -/
theorem window_mono (hb : β ∈ Set.Ioc 0 betaChi) (hr : r ≤ R) (hR : (R : ℝ) * m β ≤ D) :
    (r : ℝ) * m β ≤ D :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (m_nonneg hb)).trans hR

theorem positive (hb : β ∈ Set.Ioc 0 betaChi) (r : ℕ) : 0 < X β r :=
  susceptibility_pos (free_regular hb).nonneg _

theorem mono (hb : β ∈ Set.Ioc 0 betaChi) : Monotone (X β) :=
  susceptibility_mono (free_regular hb).nonneg

theorem dyadic_upper (hb : β ∈ Set.Ioc 0 betaChi) :
    Growth (dyadicLog (X β)) (Real.logb 2 slidingConstant) := by
  have hs := free_regular hb
  exact growth_dyadicLog (positive hb) slidingConstant_pos fun _ _ =>
    sliding_of_reflection hs.reflection hs.symmetric hs.nonneg

/-- All distances in the closed temperature band, including distances
beyond the mass window. The constant is independent of the row. -/
theorem axial_lower :
    ∃ c > (0 : ℝ), ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ r : ℕ, 1 ≤ r →
      c * Real.exp (-(r : ℝ) * m β) / (r : ℝ)^2 ≤ axial (XY.freeState β) r := by
  have hc := NonGaussian.Threshold.betaChi_pos
  refine ⟨Real.exp (-m (betaChi / 2)) / (2808 * betaChi * Real.exp 2),
    by positivity, fun β hb r hr => ?_⟩
  have hs := in_band hb
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hl := m_antitoneOn_Ioc ⟨half_pos hc, half_le_self hc.le⟩ hs hb.1
  rw [div_mul_eq_mul_div, div_div, div_le_iff₀' (by positivity), ← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith only [hl])).trans (axial_cut hs hr)

/-- The exponents here concern the absolute size. Relative powers
between arbitrary lengths require further estimates. -/
theorem absolute (D : ℝ) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ β ∈ Set.Ioc 0 betaChi, ∀ R : ℕ, 1 ≤ R → (R : ℝ) * m β ≤ D →
        c * R ≤ X β R ∧ X β R ≤ C * (R : ℝ) ^ (2 - η) := by
  have hc := NonGaussian.Threshold.betaChi_pos
  obtain ⟨η,C,hη,_,hC,h⟩ := Record.Axis.upper NonGaussian.Threshold.free_at_chi
  refine ⟨η,hη,_,by positivity,C,hC,fun β hb R hr hR => ⟨linear hb hR,?_⟩⟩
  refine le_trans ?_ (h R hr)
  exact Finset.sum_le_sum fun x _ => Threshold.free_twoPoint_mono hb.1.le hb.2 x

/-- Every sequence of growing radii in a bounded mass window
necessarily approaches the susceptibility threshold from the left. -/
theorem tendsto_betaChi {b : ℕ → ℝ} {u : ℕ → ℕ}
    (hb : ∀ n, b n ∈ Set.Ioc 0 betaChi) (hu : Tendsto u atTop atTop)
    (hm : ∀ n, (u n : ℝ) * m (b n) ≤ D) : Tendsto b atTop (𝓝[≤] betaChi) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun a ha => ?_,
    fun a ha => .of_forall fun n => (hb n).2.trans_lt ha⟩, .of_forall fun n => (hb n).2⟩
  rcases le_or_gt a 0 with h|h
  · exact .of_forall fun n => h.trans_lt (hb n).1
  have ht := (tendsto_natCast_atTop_atTop.comp hu).atTop_mul_const
    (m_pos (β := a) ⟨h,ha⟩)
  filter_upwards [ht.eventually_gt_atTop D] with n hn
  by_contra! hna
  exact hn.not_ge ((mul_le_mul_of_nonneg_left
    (m_antitoneOn_Ioc (hb n) ⟨h,ha.le⟩ hna) (Nat.cast_nonneg _)).trans (hm n))

theorem tendsto_susceptibility {b : ℕ → ℝ} {u : ℕ → ℕ}
    (hb : ∀ n, b n ∈ Set.Ioc 0 betaChi) (hu : Tendsto u atTop atTop)
    (hm : ∀ n, (u n : ℝ) * m (b n) ≤ D) : Tendsto (fun n => X (b n) (u n)) atTop atTop := by
  have hc := NonGaussian.Threshold.betaChi_pos
  exact tendsto_atTop_mono (fun n => linear (hb n) (hm n))
    ((tendsto_natCast_atTop_atTop.comp hu).const_mul_atTop (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
