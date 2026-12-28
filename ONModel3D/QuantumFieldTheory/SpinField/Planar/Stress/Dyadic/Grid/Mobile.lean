module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Walk

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel

/-! # Uniform variance and exponential moments of a one-step signal -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Window

variable (W : Window) {k ℓ u : ℝ} {r : ℕ} {ν μ : Law}

/-- The two adjacent windows have joint lattice diameter at most one net spacing. -/
theorem variance_step (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ)
    (g : SpinGroup 3) (hu : u ≤ 2) (z : Point 2) {v : Point 2} (hv : ‖v‖ ≤ 1)
    (s : Finset Site) :
    Signal.variance ν s (fun x =>
      ℓ * (W.weight ν k ℓ g u (z + v) none x - W.weight ν k ℓ g u z none x)) ≤
      27 * W.price k ^ 2 := by
  classical
  let w := fun x => ℓ * (W.weight ν k ℓ g u (z + v) none x - W.weight ν k ℓ g u z none x)
  let t := s.filter (fun x => w x ≠ 0)
  rw [variance_trim]
  rcases t.eq_empty_or_nonempty with ht | ⟨x₀, hx₀⟩
  · change Signal.variance ν t w ≤ _
    simp only [ht, Signal.variance, Finset.sum_empty]
    positivity
  have he (x : Site) (hx : x ∈ t) :
      ∃ y, y ∈ ({z, z + v} : Set (Point 2)) ∧ ‖embed x - y‖ ≤ (ℓ - 1) / 2 := by
    by_cases hh : W.weight ν k ℓ g u z none x ≠ 0
    · exact ⟨z, by simp, W.weight_margin hk hℓ hh⟩
    have h := (Finset.mem_filter.mp hx).2
    unfold w at h
    rw [not_ne_iff.mp hh, sub_zero] at h
    exact ⟨z + v, by simp, W.weight_margin hk hℓ (right_ne_zero_of_mul h)⟩
  refine Signal.variance_le_of_box (x₀ := x₀) hν (by linarith : 1 ≤ ℓ)
    (W.price_pos (by linarith : 1 ≤ k)).le ?_ (fun x _ =>
      W.weight_step ν (by linarith) (by linarith) g hu z hv x)
  intro x hx
  obtain ⟨y, hy, by'⟩ := he x hx
  obtain ⟨a, ha, ba⟩ := he x₀ hx₀
  have hd : ‖y - a‖ ≤ 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ha
    rcases hy with rfl | rfl <;> rcases ha with rfl | rfl <;>
      simp [hv]
  apply mem_box_floor (by linarith : 0 ≤ ℓ)
  rw [← norm_embed, embed_sub,
    show embed x - embed x₀ = (embed x - y) + (y - a) - (embed x₀ - a) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add by' hd))
    ba).trans_eq (by ring))

theorem controlled_step (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (g : SpinGroup 3) (hu : u ≤ 2) (z : Point 2)
    (hw : ∀ x, W.weight ν k ℓ g u z none x ≠ 0 → x ∈ box r)
    {v : Site} (hv : v ∈ box 1) (hμ : Input ν (r + 1) μ) (j : Fin 2) :
    Posterior.Controlled μ (Signal.rate (27 * W.price k ^ 2)) (max 2 (27 * W.price k ^ 2))
      (fun σ => ℓ * (W.channel ν r k ℓ g u z none j (moveSpin v σ) -
        W.channel ν r k ℓ g u z none j σ)) := by
  have hv' : ‖embed v‖ ≤ 1 := by simpa only [norm_embed, Nat.cast_one] using mem_box_norm.mp hv
  have hs (x : Site) (hx : W.weight ν k ℓ g u z none x ≠ 0) : x ∈ box (r + 1) := by
    exact mem_box_norm.mpr ((mem_box_norm.mp (hw x hx)).trans (Nat.cast_le.mpr (by omega)))
  have he : W.channel ν r k ℓ g u z none j = W.channel ν (r + 1) k ℓ g u z none j := by
    funext σ
    rw [W.channel_eq_tsum hw, W.channel_eq_tsum hs]
  have hh := Posterior.controlled_field hν
    (W.variance_step hν hk hℓ g hu z hv' (box (r + 1))) (Finset.Subset.refl _) hμ j
  convert hh using 1
  funext σ
  have hm := congrFun (W.channel_shift hw hv j) σ
  rw [hm, he, channel, channel, Signal.field, Signal.field, Signal.field,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end Window

theorem Net.controlled_step (W : Window) (H : Marks) {ν μ : Law} {k : ℕ}
    {ℓ M : ℝ} {v : Site} (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (hv : v ∈ box 1)
    (hμ : Input ν (Net.reach ℓ M + 1) μ) (ω : Net.Public H)
    (i : Net.Index k M × Fin 2) :
    Posterior.Controlled μ (Signal.rate (Net.variancePrice W k))
      (max 2 (Net.variancePrice W k)) (fun σ => ℓ *
        ((Net.table W ν H k ℓ M ω).signal i (moveSpin v σ) -
          (Net.table W ν H k ℓ M ω).signal i σ)) :=
  W.controlled_step hν hk hℓ ω.2.1 (H.range ω.2.2 i.1).2 _
    (fun _ => Net.weight_mem W ν hk hℓ hM ω.1 ω.2.1 i.1 (H.height ω.2.2 i.1) none) hv hμ i.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
