module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! Uniformity in the direction of the second center. The sphere uses
the ambient norm, so the radial power at its points is retained when
the center moves. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {ε : ℝ}

private theorem uniform_sphere {α : Type} (F : α → ℝ) (G : Point 2 → ℝ)
    (Near : ℝ → Point 2 → α → Prop)
    (move : ∀ {δ ρ x y a}, Near δ x a → δ + dist x y < ρ → Near ρ y a)
    (hc : ∀ x : Point 2, 0 ≠ x → ContinuousAt G x)
    (fixed : ∀ x : Point 2, 0 ≠ x → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a, Near δ x a → dist (F a) (G x) ≤ ε)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Point 2, ‖x‖ = 1 → ∀ a, Near δ x a → |F a - G x| ≤ ε := by
  by_contra! bad
  choose p hp a ha hb using fun j => bad _ (Critical.Rotation.radius_pos j)
  obtain ⟨y,hy,φ,hφ,ht⟩ := (isCompact_sphere (0 : Point 2) 1).tendsto_subseq
    (x := p) (fun j => Metric.mem_sphere.mpr (by rw [dist_zero_right, hp]))
  have h0 : 0 ≠ y := by
    have h1 : ‖y‖ = 1 := by simpa using (Metric.mem_sphere.mp hy)
    exact (norm_pos_iff.mp (zero_lt_one.trans_eq h1.symm)).symm
  obtain ⟨ρ,hρ,hf⟩ := fixed y h0 _ (half_pos hε)
  have hm := (Critical.Rotation.radius_tendsto.comp hφ.tendsto_atTop).add
    (ht.dist (tendsto_const_nhds (x := y)))
  rw [dist_self,add_zero] at hm
  obtain ⟨j,hj,he⟩ := ((hm.eventually_lt_const hρ).and
    (Metric.tendsto_nhds.mp ((hc y h0).tendsto.comp ht) _ (half_pos hε))).exists
  apply (hb (φ j)).not_ge
  rw [← Real.dist_eq]
  exact (dist_triangle_right _ _ (G y)).trans
    ((add_le_add (hf _ (move (ha (φ j)) hj)) he.le).trans_eq (add_halves ε))

private theorem continuous_pair (Δ : ℝ) (x : Point 2) (hx : 0 ≠ x) :
    ContinuousAt (powerKernel Δ 0) x :=
  (radius_continuous.comp (continuous_const.sub continuous_id)).continuousAt.rpow_const
    (.inl (radius_pos (sub_ne_zero.mpr hx)).ne')

theorem sphere_pair (Δ : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Point 2, ‖x‖ = 1 → dist y x < δ →
      |powerKernel Δ 0 y - powerKernel Δ 0 x| ≤ ε := by
  have hm {δ ρ : ℝ} {x y a : Point 2} (ha : dist a x < δ) (h : δ + dist x y < ρ) :
      dist a y < ρ :=
    (dist_triangle _ _ _).trans_lt ((add_lt_add_left ha _).trans h)
  have hf (x : Point 2) (hx : 0 ≠ x) (ε : ℝ) (he : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ a, dist a x < δ →
        dist (powerKernel Δ 0 a) (powerKernel Δ 0 x) ≤ ε := by
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (continuous_pair Δ x hx) ε he
    exact ⟨δ,hδ,fun _ ha => (hd ha).le⟩
  obtain ⟨δ,hδ,hd⟩ := uniform_sphere (powerKernel Δ 0) (powerKernel Δ 0)
    (fun δ x a => dist a x < δ) hm (continuous_pair Δ) hf hε
  exact ⟨δ,hδ,fun x y hx => hd x hx y⟩

private theorem close_pair {P : List (Point 2)} {x : Point 2} {δ : ℝ} (hl : P.length = 2)
    (hp : ∀ p ∈ P, dist p x < δ) : Cloud.Close δ P (List.replicate 2 x) := by
  refine List.forall₂_of_length_eq_of_get (by simp [hl]) fun i hi hx => ?_
  rw [List.eq_of_mem_replicate ((List.replicate 2 x).get_mem ⟨i,hx⟩)]
  exact hp _ (P.get_mem _)

theorem sphere (h : Input ν S z μ Δ) (hb : CollisionLaw μ Δ b) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Point 2, ‖x‖ = 1 → ∀ X Y : List (Point 2),
      X.length = 2 → Y.length = 2 → (X ++ Y).Nodup →
      (∀ p ∈ X, ‖p‖ < δ) → (∀ q ∈ Y, dist q x < δ) →
      |Spot.list ν z X Y - b 2 * powerKernel Δ 0 x ^ 2| ≤ ε := by
  let Near (δ : ℝ) (x : Point 2) (a : List (Point 2) × List (Point 2)) :=
    a.1.length = 2 ∧ a.2.length = 2 ∧ (a.1 ++ a.2).Nodup ∧
      (∀ p ∈ a.1, ‖p‖ < δ) ∧ (∀ q ∈ a.2, dist q x < δ)
  have hm {δ ρ x y a} (ha : Near δ x a) (hd : δ + dist x y < ρ) : Near ρ y a := by
    refine ⟨ha.1,ha.2.1,ha.2.2.1,fun p hp => ?_,fun q hq => ?_⟩
    · exact (ha.2.2.2.1 p hp).trans_le ((le_add_of_nonneg_right dist_nonneg).trans hd.le)
    · exact (dist_triangle q x y).trans_lt ((add_lt_add_left (ha.2.2.2.2 q hq) _).trans hd)
  have hf (x : Point 2) (hx : 0 ≠ x) (ε : ℝ) (he : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ a, Near δ x a →
        dist (Spot.list ν z a.1 a.2) (b 2 * powerKernel Δ 0 x ^ 2) ≤ ε := by
    obtain ⟨δ,hδ,hd⟩ := Cloud.readout_collision h hb 2 hx ε he
    refine ⟨δ,hδ,?_⟩
    rintro a ⟨hl,hr,hi,hp,hq⟩
    rw [Real.dist_eq]
    exact hd _ _ hi (close_pair hl (by simpa only [dist_zero_right] using hp)) (close_pair hr hq)
  obtain ⟨δ,hδ,hd⟩ := uniform_sphere (fun a : List (Point 2) × List (Point 2) => Spot.list ν z a.1 a.2)
    (fun x => b 2 * powerKernel Δ 0 x ^ 2) Near hm
    (fun x hx => continuousAt_const.mul ((continuous_pair Δ x hx).pow 2)) hf hε
  exact ⟨δ,hδ,fun x hx X Y hl hr hi hp hq => hd x hx (X,Y) ⟨hl,hr,hi,hp,hq⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
