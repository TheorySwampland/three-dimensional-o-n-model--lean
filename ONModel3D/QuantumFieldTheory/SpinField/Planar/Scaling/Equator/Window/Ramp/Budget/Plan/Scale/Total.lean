module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Remaining
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The stopped magnetic price summed over every remaining block
count, and the two costs paid against the initial number of blocks.
A different set of unread blocks and a different prior prediction
are allowed at every prefix. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Scale NonGaussian
open NonGaussian.Threshold (axial_pos boxSum_pos)

variable {ν : State} {R : ℕ} {N A : ℝ} (t : Grid ν R N) {U : Finset Site} {c : Site}

theorem next_price (S : Finset ↥(t.B U)) (V : Finset Site) (H : Site → t.Ω U → ℝ)
    (hh : ∀ x ∈ V, Unseen t.k S (H x)) (hp : ∀ x ∈ V, ∀ ω, 0 ≤ H x ω)
    (hb : (∑ x ∈ V, ∫ ω, H x ω ∂(t.law U).toMeasure) ≤
      A * (boxSum ν R / precision t.α ν R t.r)) :
    (∑ x ∈ V, ∫ ω, H x ω * t.pending S x ω ∂(t.law U).toMeasure) ≤
      512000 * A * ((S.card:ℝ)⁻¹ * factor ν R t.r N t.α t.J t.f) := by
  have hn := t.size.base
  refine (sum_le_sum fun x hx => t.pending_le (hh x hx) (hp x hx) x).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hb (mul_nonneg (by positivity) t.moment_nonneg)).trans_eq ?_
  unfold factor δ
  simp only [div_eq_mul_inv,mul_inv]
  ring

/-- The position average is taken on the actual plan law. The
prediction budget may already include an integral in the height. -/
theorem total_price (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (ha : 0 ≤ A)
    (S : ℕ → Finset ↥(t.B U)) (V : Finset Site) (H : ℕ → Site → t.Ω U → ℝ)
    (hs : ∀ m ∈ Icc 1 (t.B U).card, (S m).card = m)
    (hh : ∀ m ∈ Icc 1 (t.B U).card, ∀ x ∈ V, Unseen t.k (S m) (H m x))
    (hp : ∀ m ∈ Icc 1 (t.B U).card, ∀ x ∈ V, ∀ ω, 0 ≤ H m x ω)
    (hb : ∀ m ∈ Icc 1 (t.B U).card, (∑ x ∈ V, ∫ ω, H m x ω ∂(t.law U).toMeasure) ≤
      A * (boxSum ν R / precision t.α ν R t.r)) :
    (∑ m ∈ Icc 1 (t.B U).card, ∑ x ∈ V,
      ∫ ω, H m x ω * t.pending (S m) x ω ∂(t.law U).toMeasure) ≤
      512000 * A * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2)) := by
  have h := t.resolution.permutation t.stop t.ratio (t.block_cube hu hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun m hm => (t.next_price (S m) V (H m) (hh m hm)
    (hp m hm) (hb m hm)).trans_eq (by rw [hs m hm])

theorem terminal_price (hu : U ⊆ move c (box (2*R))) :
    ((t.B U).card:ℝ) * survive t.α (step t.J) (Q ν t.r N) (D ν t.r N) N t.f ≤
      343 * N^(-epsilon t.α) := by
  refine (mul_le_mul_of_nonneg_right (t.size.candidates hu)
    (survive_pos t.size.base ..).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.stop.terminal t.size.one) (by norm_num)

theorem restore_price (hu : U ⊆ move c (box (2*R))) {K : ℝ} (hk : 1 ≤ K)
    (hr : K * N^t.σ ≤ t.r) :
    (∑ i ∈ range t.f, ((t.B U).card:ℝ) *
      survive t.α (step t.J) (Q ν t.r N) (D ν t.r N) N i *
      whiteCost ν R t.r N t.α (step t.J) K (t.height i)) ≤
      343 * (t.J * allowance t.α t.C K N) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (t.resolution.restore_sum t.stop t.ratio hk hr) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hν := t.resolution.growth.free
  have hw := density_pos hν t.α t.size.positive t.outer
  have ha := (axial_pos hν (nearRadius t.r N t.α (step t.J) K (t.height i))).le
  have hn := t.size.base
  have hc : 0 ≤ whiteCost ν R t.r N t.α (step t.J) K (t.height i) := by
    unfold whiteCost
    positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (t.size.candidates hu)
    (survive_pos t.size.base ..).le) hc).trans_eq (by unfold δ height; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
