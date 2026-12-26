module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare.Gaussian
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare.Arrow
import Mathlib.Tactic

/-! Sum the component estimates. The number of tested directions is
always eight, independent of the size and degree of the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare

open MeasureTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {β Δ b C K R d : ℝ}
  {ω : World N V E m} {e : E}

variable [Fintype V] [Fintype E] {G : Graph N V E} {t : E → ℝ}

theorem sum_le {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℝ) {B : ℝ}
    (h : ∀ i ∈ S, Integrable (f i) μ ∧ (∫ ω, f i ω ∂μ) ≤ B) :
    Integrable (fun ω => ∑ i ∈ S, f i ω) μ ∧
      (∫ ω, ∑ i ∈ S, f i ω ∂μ) ≤ S.card * B := by
  refine ⟨integrable_finsetSum _ fun i hi => (h i hi).1,?_⟩
  rw [integral_finsetSum _ (fun i hi => (h i hi).1)]
  exact (sum_le_sum fun i hi => (h i hi).2).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem alarm_le (hr : Radial.Control G t m Δ e) (hb : 0 < b) (hb' : b ≤ 1)
    (hm : (m:ℝ)*Δ ≤ b) (hs : b ≤ Buffer.threshold G.β) (hC : 0 ≤ C) :
    Integrable (alarm C (C * Real.sqrt b) e) (Tilted.law G t m Δ) ∧
      (∫ ω, alarm C (C * Real.sqrt b) e ω ∂Tilted.law G t m Δ) ≤
        36 * Real.sqrt (Buffer.constant G.β) * Real.exp (-(decay G.β) * C^2) := by
  obtain ⟨hi,hu⟩ := sum_le univ (center C e) (fun p _ => center_le hr (hm.trans hs) hC p)
  have h (i : Index E) (hi : i ∈ Fill.indices {e}) : Radial.Control G t m Δ i.1.1.1 := by
    rwa [mem_singleton.mp ((Fill.mem_indices i).mp hi)]
  obtain ⟨hj,hv⟩ := sum_le (Fill.indices {e}) (path (C * Real.sqrt b))
    (fun i hi => path_le i (h i hi) hb hb' hm hs hC)
  refine ⟨hi.add hj,?_⟩
  unfold alarm
  rw [integral_add hi hj]
  refine (add_le_add hu hv).trans_eq ?_
  simp only [card_univ,Fintype.card_bool,Fill.card_indices,card_singleton]
  push_cast
  ring

theorem counts_le (hr : Radial.Control G t m Δ e) (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    (C : ℝ) :
    Integrable (fun ω => ∑ p : Bool, excess G t Δ (C^2) (e,p) ω) (Tilted.law G t m Δ) ∧
      (∫ ω, ∑ p : Bool, excess G t Δ (C^2) (e,p) ω ∂Tilted.law G t m Δ) ≤
        2 * Old.D G.β * Real.exp (-(decay G.β) * C^2) := by
  obtain ⟨hi,hu⟩ := sum_le univ (fun p => excess G t Δ (C^2) (e,p))
    (fun p _ => excess_le (e,p) hr hm _)
  refine ⟨hi,hu.trans ?_⟩
  rw [card_univ,Fintype.card_bool,Nat.cast_ofNat,← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg two_pos.le (Old.D_pos G.pos).le)
  linarith only [mul_le_mul_of_nonneg_right (decay_le G.β) (sq_nonneg C)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare
end
