module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Block

/-! A site in a filled component sees a long obstacle path at a distance
comparable to the extent of that path, continuity/road.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {D : Set Site} {a x : Site} {l : ℕ}

/-- A site in a filled component whose diameter is between `l` and `2l` has
within distance `2l` an obstacle path of extent at least `l`. -/
theorem hull_obstacle (ha : a ∈ D) (hx : x ∈ hull D a) (hl : 0 < l)
    (hlow : ∃ p ∈ hull D a, ∃ q ∈ hull D a, (l:ℝ) ≤ dist p q)
    (hup : ∀ p ∈ hull D a, ∀ q ∈ hull D a, dist p q ≤ 2*(l:ℝ)) :
    ∃ u ∈ D, ∃ v, dist x u ≤ 2*(l:ℝ) ∧ (linked D).Reachable u v ∧ (l:ℝ) ≤ dist u v := by
  obtain ⟨p, hp, q, hq, h⟩ := hlow
  obtain ⟨u, hu, v, hv, h⟩ := fill_extent hp hq h hl
  exact ⟨u, cluster_subset ha hu, v, hup x hx u (subset_fill _ hu),
    (SimpleGraph.Reachable.symm hu).trans hv, h⟩

/-- The same statement for every filled component of diameter at least `l`,
at one of the dyadic scales above `l`. -/
theorem hull_obstacle_scale (hD : (cluster D a).Finite) (ha : a ∈ D) (hx : x ∈ hull D a)
    (hl : 0 < l) (hlow : ∃ p ∈ hull D a, ∃ q ∈ hull D a, (l:ℝ) ≤ dist p q) :
    ∃ n : ℕ, ∃ u ∈ D, ∃ v, dist x u ≤ 2*(2^n*l:ℝ) ∧ (linked D).Reachable u v ∧
      (2^n*l:ℝ) ≤ dist u v := by
  classical
  let Q (n : ℕ) : Prop := ∃ p ∈ hull D a, ∃ q ∈ hull D a, (2^n*l:ℝ) ≤ dist p q
  have h₀ : Q 0 := by simpa [Q] using hlow
  have hex : ∃ n, ¬ Q n := by
    obtain ⟨C, hC⟩ := (fill_finite hD).isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2*C) (one_lt_two (α := ℝ))
    refine ⟨n, ?_⟩
    rintro ⟨p, hp, q, hq, h⟩
    have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
    have := dist_le_norm_add_norm p q
    have := hC p hp
    have := hC q hq
    have := mul_le_mul_of_nonneg_left hl' (pow_nonneg zero_le_two n : (0:ℝ) ≤ 2^n)
    linarith
  obtain ⟨n, hn, hs⟩ : ∃ n, Q n ∧ ¬ Q (n+1) := by
    by_contra h
    push Not at h
    obtain ⟨m, hm⟩ := hex
    exact hm (Nat.rec h₀ (fun n => h n) m)
  have hup : ∀ p ∈ hull D a, ∀ q ∈ hull D a, dist p q ≤ 2*((2^n*l : ℕ):ℝ) := by
    intro p hp q hq
    by_contra hc
    refine hs ⟨p, hp, q, hq, ?_⟩
    push_cast at hc
    rw [pow_succ]
    linarith
  obtain ⟨u, hu, v, h₁, h₂, h₃⟩ := hull_obstacle (l := 2^n*l) ha hx (by positivity)
    (by simpa [Q] using hn) hup
  push_cast at h₁ h₃
  exact ⟨n, u, hu, v, h₁, h₂, h₃⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
