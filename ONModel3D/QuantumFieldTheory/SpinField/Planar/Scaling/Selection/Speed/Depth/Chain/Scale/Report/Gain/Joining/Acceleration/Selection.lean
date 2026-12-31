module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Calibration
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-! A single low exponent and operator bound work for all
sufficiently large powers of the radial step. The spectral
margin is selected before the block depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Network.Flow Network.Flow.Slot Calibration.High

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u

variable {M : ℕ} {B K d : ℝ}

omit [CompleteSpace H] in
private theorem exponent (hB : 1 < B) (hr : m.a*γ = B^d) (hd : (M:ℝ)+4 < d) :
    ∃ D, (M:ℝ)+4 ≤ D ∧ D < d ∧ m.α*(m.a*γ) ≤ B^D := by
  have hb := zero_lt_one.trans hB
  have hs : m.α*(m.a*γ) < B^d := by
    rw [← hr]
    exact mul_lt_of_lt_one_left (mul_pos m.positive h.radius) m.split.back.2
  have ht : Tendsto (fun x : ℝ => B^x) (𝓝[<] d) (𝓝 (B^d)) :=
    ((Real.continuous_const_rpow hb.ne').tendsto d).mono_left nhdsWithin_le_nhds
  have hu : ∀ᶠ x in 𝓝[<] d, x < d := self_mem_nhdsWithin
  obtain ⟨D,hD,he,hl⟩ := (hu.and ((ht.eventually_const_lt hs).and
    ((eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨D,hl.le,hD,he.le⟩

theorem prepare (hB : 1 < B) (hr : m.a*γ = B^d) (hd : (M:ℝ)+4 < d)
    (hK : 0 ≤ K) (k : ℕ) :
    ∃ C D, ∀ᶠ n : ℕ in atTop, Budget M C (B^n) D d ∧
      ∀ (I : Type) [Fintype I] (w : Child m I (B^n) K k),
        ∃ a : Data E U, a.Bounds C (B^n) D d ∧
          a.J = w.J ∧ (∀ j, a.Q j = m.Q) ∧ (∀ j, a.S j = m.S) ∧
          (∀ j, a.A j = w.step n) := by
  obtain ⟨D,hD,hgap,hδ⟩ := exponent m hB hr hd
  obtain ⟨C,hC,hL⟩ := propagation m
  have hc := expense_one m K C k
  have hs := (perturb_limit m K C).mul_const (total k (loss m K))
  rw [zero_mul] at hs
  refine ⟨(expense m K C k)^2,D,?_⟩
  filter_upwards [powers hB (show 1 ≤ (expense m K C k)^2 from one_le_pow₀ hc) hD hgap,
    (error_limit m C).eventually_le_const zero_lt_one,
    hs.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hb he hp
  refine ⟨hb,fun I _ w => ?_⟩
  obtain ⟨L,hm,hL'⟩ := hL n
  have ht : (m.α*(m.a*γ))^n ≤ (B^n)^D := by
    have hu := (zero_lt_one.trans hB).le
    rw [← Real.rpow_natCast_mul hu,mul_comm (n:ℝ) D,Real.rpow_mul_natCast hu]
    exact pow_le_pow_left₀ (mul_nonneg m.split.back.1 (mul_pos m.positive h.radius).le) hδ n
  obtain ⟨a,ha,hq,ht',hu⟩ := w.calibrated hK hC hb.pos (high_power (zero_lt_one.trans hB)
    hr n) ht hm hL' he hp
  exact ⟨a.data,a.bounds hc hb.pos,ha,hq,ht',hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
