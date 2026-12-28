module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Weight

import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! # Uniform estimates for the scalar channels of the grid -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

theorem norm_embed (x : Site) : ‖embed x‖ = ‖x‖ := by
  rw [show embed x = latticePoint 1 x from funext fun i => (one_mul _).symm]
  simpa using norm_sample_site ⟨1, one_pos⟩ x

theorem embed_sub (x y : Site) : embed (x - y) = embed x - embed y := by
  ext i
  simp [embed]

private theorem mem_box_floor {x : Site} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hx : ‖x‖ ≤ ℓ) :
    x ∈ box ⌊ℓ⌋₊ := by
  rw [mem_box_norm, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  have hi := (norm_le_pi_norm x i).trans hx
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    Nat.cast_le, Nat.le_floor_iff hℓ]
  simpa only [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] using hi

theorem variance_trim (ν : Law) (s : Finset Site) (w : Site → ℝ) :
    Signal.variance ν s w = Signal.variance ν (s.filter fun x => w x ≠ 0) w := by
  classical
  simp only [Signal.variance, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : w x = 0
  · simp [hx]
  rw [ite_eq_left hx]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : w y = 0 <;> simp [hy]

namespace Window

variable (W : Window) {ν μ : Law} {r : ℕ} {k ℓ u : ℝ}

theorem variance_weight (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (g : SpinGroup 3) (z : Point 2)
    (b : Option Posterior.Axis) (s : Finset Site) :
    Signal.variance ν s (W.weight ν k ℓ g u z b) ≤ 27 * W.price k ^ 2 := by
  classical
  let w := W.weight ν k ℓ g u z b
  let t := s.filter (fun x => w x ≠ 0)
  rw [variance_trim]
  rcases t.eq_empty_or_nonempty with ht | ⟨x₀, hx₀⟩
  · change Signal.variance ν t w ≤ _
    simp only [ht, Signal.variance, Finset.sum_empty]
    positivity
  have hn (x : Site) (hx : x ∈ t) : ‖embed x - z‖ ≤ ℓ / 2 :=
    W.weight_support hk hℓ (Finset.mem_filter.mp hx).2
  refine Signal.variance_le_of_box (x₀ := x₀) hν (by linarith : 1 ≤ ℓ)
    (W.price_pos (by linarith : 1 ≤ k)).le ?_ (fun x _ =>
      W.weight_le ν (by linarith) ℓ g hu z b x)
  intro x hx
  apply mem_box_floor (by linarith : 0 ≤ ℓ)
  rw [← norm_embed, embed_sub, ← sub_sub_sub_cancel_right (embed x) (embed x₀) z]
  exact (norm_sub_le _ _).trans ((add_le_add (hn x hx) (hn x₀ hx₀)).trans_eq (by ring))

def channel (ν : Law) (r : ℕ) (k ℓ : ℝ) (g : SpinGroup 3) (u : ℝ)
    (z : Point 2) (b : Option Posterior.Axis) (i : Fin 2) : Observable :=
  Signal.field (box r) (W.weight ν k ℓ g u z b) i

theorem controlled_channel (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Input ν r μ) (g : SpinGroup 3)
    (z : Point 2) (b : Option Posterior.Axis) (i : Fin 2) :
    Posterior.Controlled μ (Signal.rate (27 * W.price k ^ 2)) (max 2 (27 * W.price k ^ 2))
      (W.channel ν r k ℓ g u z b i) :=
  Posterior.controlled_field hν (W.variance_weight hν hk hℓ hu g z b _) (Finset.Subset.refl _)
    hμ i

theorem channel_bound (ν : Law) (r : ℕ) (hk : 1 ≤ k) (ℓ : ℝ) (g : SpinGroup 3)
    (hu : u ≤ 2) (z : Point 2) (b : Option Posterior.Axis) (i : Fin 2)
    (σ : SpinConfiguration 2) :
    |W.channel ν r k ℓ g u z b i σ| ≤ (box r).card * (W.price k * normalization ν ℓ) := by
  rw [channel, Signal.field, ← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_)
  rw [abs_mul]
  have hi : |(σ x).val i| ≤ 1 := (Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le (σ x).val i).trans_eq (norm_eq_of_mem_sphere (σ x)))
  exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans (W.weight_le ν hk ℓ g hu z b x)

theorem measurable_channel {Ω : Type} [MeasurableSpace Ω] (ν : Law) (r : ℕ) (k ℓ : ℝ)
    {g : Ω → SpinGroup 3} {u : Ω → ℝ} {z : Ω → Point 2} (hg : Measurable g)
    (hu : Measurable u) (hz : Measurable z) (b : Option Posterior.Axis) (i : Fin 2) :
    Measurable fun p : Ω × SpinConfiguration 2 =>
      W.channel ν r k ℓ (g p.1) (u p.1) (z p.1) b i p.2 :=
  Finset.measurable_fun_sum _ fun x _ =>
    ((W.measurable_weight ν k ℓ hg hu hz b x).comp measurable_fst).mul
      ((coordinate_bounded x i).1.comp measurable_snd)

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
