module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Array
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! First fix the delay and all template expenses. One
depth suffices for the majorant and the finite-dimensional
correction on every translated grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (price price_pos scale shrinkBy Mass Local Room Placement)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (place measurable_place local_place place_price
  shift translate marks_shift)
open Calibration.High (Panel)
variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {p : Placement F u}
    {h : Room F u η γ} {a n : ℕ}

open Letter.Period.Magnetic.Packing (Grid)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U H : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {δ C b D d P : ℝ} {l k : ℕ}
    {m : Panel h p H U} {L L₀ L₁ : U ≃L[ℝ] U}

local notation "E" => Mass F u

variable {M : ℕ} {K B : ℝ} (w : Collar F u r δ a) (c : Child m (Grid l) b K k)

omit [CompleteSpace H] in
theorem cutoff (hB : 1 < B) (hr : m.a*γ = B^d) (hd : (M:ℝ)+4 < d) :
    ∃ D, (M:ℝ)+4 ≤ D ∧ D < d ∧ m.α*(m.a*γ) ≤ B^D := by
  have hp := zero_lt_one.trans hB
  have he : m.α*(m.a*γ) < B^d := by
    rw [← hr]
    exact mul_lt_of_lt_one_left (mul_pos m.positive h.radius) m.split.back.2
  have ht := ((Real.continuous_const_rpow hp.ne').tendsto d).eventually_const_lt he
  obtain ⟨D,hD,hu,hv⟩ := ((show ∀ᶠ x in 𝓝[<] d, x < d from self_mem_nhdsWithin).and
    (((eventually_gt_nhds hd).and ht).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨D,hu.le,hD,hv.le⟩

theorem depths (hB : 1 < B) (hr : m.a*γ = B^d) (hd : (M:ℝ)+4 < d)
    (hK : 0 ≤ K) (k : ℕ) :
    ∃ P D, 1 ≤ P ∧ gain m a ≤ P ∧ ∀ᶠ e : ℕ in atTop, Budget M (P^2+1) (B^e) D d ∧
      ∀ l (c : Child m (Grid l) (B^e) K k),
        (∀ x, m.Q (w.step m l (e-a) (m.S x)) = m.Q (c.step e (m.S x))) →
        ∃ z : ArrayData (Grid l) E U P (B^e) D d, z.J = c.J ∧
          (∀ j, z.Q j = m.Q) ∧ (∀ j, z.S j = m.S) ∧ (∀ j, z.A j = w.step m l (e-a)) := by
  obtain ⟨D,hD,hgap,hδ⟩ := cutoff hB hr hd
  obtain ⟨C,hC,hL⟩ := propagation m
  obtain ⟨L₀,h₀,_⟩ := hL a
  let R := cost m a k K C L₀
  have hc : 1 ≤ R := (expense_one m K C k).trans (le_max_left _ _)
  have hs := (perturb_limit m K C).mul_const (total k (loss m K))
  rw [zero_mul] at hs
  refine ⟨R,D,hc,(le_max_right _ _).trans (le_max_right _ _),?_⟩
  filter_upwards [powers hB (show 1 ≤ R^2+1 by linarith only [sq_nonneg R]) hD hgap,
    (tendsto_sub_atTop_nat a).eventually ((error_limit m C).eventually_le_const zero_lt_one),
    hs.eventually_le_const (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop a]
    with e hb he hp hg
  refine ⟨hb,fun l c hq => ?_⟩
  obtain ⟨L,hm,hL'⟩ := hL e
  obtain ⟨L₁,h₁,hc'⟩ := hL (e-a)
  have ht : (m.α*(m.a*γ))^e ≤ (B^e)^D := by
    have hu := (zero_lt_one.trans hB).le
    rw [← Real.rpow_natCast_mul hu,mul_comm (e:ℝ) D,Real.rpow_mul_natCast hu]
    exact pow_le_pow_left₀ (mul_nonneg m.split.back.1 (mul_pos m.positive h.radius).le) hδ e
  refine array w c hb.pos hK hC ?_ ?_ h₀ h₁ (L := L) ?_ hc' ?_ he ?_ ?_
  all_goals rw [Nat.add_sub_of_le hg]
  · exact high_power (zero_lt_one.trans hB) hr e
  · exact ht
  · exact hm
  · exact hL'
  · exact hp
  · exact hq


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag
end
