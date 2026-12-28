module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Place

/-!
# The two normal faces

On the mirror the functional vanishes. The far face is divided into dyadic
shells, each with its own bound. Both statements pass to the lattice faces
up to an arbitrary error.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement.Fold (M)
open Scaling.Collision (cell)
open Functional (mirror spinAt bondAt)
open Overlap (head)
open Finset (Icc)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ} {p : Point 2} {H : ℝ} {N : ℕ}

/-- A linear bound in lattice units passes to the limit of the coordinate. -/
theorem limit_le {x : ℕ → ℤ} {q c : ℝ}
    (hx : Tendsto (fun j => (x j : ℝ) / r j) (hyperfilter ℕ) (𝓝 q))
    (h : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), |(x j : ℝ)| ≤ c * r j)
    (hr : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), 0 < r j) : |q| ≤ c := by
  refine le_of_tendsto hx.abs ?_
  filter_upwards [h, hr] with j hj hrj
  have hr' : (0 : ℝ) < r j := by exact_mod_cast hrj
  rwa [abs_div, abs_of_pos hr', div_le_iff₀ hr']

theorem coordinate_ne {q₀ q₁ q₂ : ℝ} (k : Fin 3)
    (h₁ : (![q₀, q₁, q₂] : Point 2) k ≠ p k) (h₂ : (![q₀, q₁, q₂] : Point 2) k ≠ mirror p k) :
    (![q₀, q₁, q₂] : Point 2) ≠ p ∧ (![q₀, q₁, q₂] : Point 2) ≠ mirror p :=
  ⟨fun e => h₁ (congrFun e k), fun e => h₂ (congrFun e k)⟩

/-- The two normal faces. -/
theorem normal_faces (hm : Moves ν z a b r h) (hr : Tendsto r atTop atTop) (hp : 0 < p 0)
    (hH : 2 * p 0 ≤ H) {m : ℕ → ℝ}
    (hnear : ∀ s t, functional ν z a b r h (bondAt 0 ![0, s, t] + double p) = 0)
    (hfar : ∀ i ≤ N, ∀ s t, |s| ≤ 2 ^ i * H → |t| ≤ 2 ^ i * H →
      (i = 0 ∨ 2 ^ i * H ≤ 2 * max |s| |t|) →
        |functional ν z a b r h (bondAt 0 ![H, s, t] + double p)| ≤ m i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      let V := fun i y => face ν z a b r h (cell (mesh (r j)) p) (M (cell (mesh (r j)) p)) j i y
      (∀ k ≤ N, ∀ t u : ℤ, InShell (2 ^ k * (H * r j)) k (t, u) →
        |V 0 (site (⌊H * r j⌋₊, t, u))| ≤ m k + δ) ∧
      ∀ t u : ℤ, |(t : ℝ)| ≤ 2 ^ N * H * r j → |(u : ℝ)| ≤ 2 ^ N * H * r j →
        |V 0 (site (0, t, u))| ≤ 0 + δ := by
  have hH₀ : 0 < H := by linarith
  have hr₀ : ∀ᶠ j in atTop, 0 < r j := hr.eventually_gt_atTop 0
  have hru := hyper_le hr₀
  have hfl := floor_tendsto hr hH₀.le
  have hcoord {x : ℤ} {c R : ℝ} {j : ℕ} (hj : 0 < r j) (hx : |(x : ℝ)| ≤ c * r j) (hc : c ≤ R) :
      |(x : ℝ) / r j| ≤ R := by
    have hj' : (0 : ℝ) < r j := by exact_mod_cast hj
    rw [abs_div, abs_of_pos hj', div_le_iff₀ hj']
    exact hx.trans (mul_le_mul_of_nonneg_right hc hj'.le)
  have hshell (k : ℕ) (hk : k ≤ N) := face_bound hm hr hp 0
    (Y := fun j => {y | y.1 = (⌊H * r j⌋₊ : ℤ) ∧ InShell (2 ^ k * (H * r j)) k y.2})
    (R := 2 ^ k * H + H) (B := m k)
    (by
      filter_upwards [hr₀] with j hj y hy
      obtain ⟨h₁, h₂, h₃, -⟩ := hy
      rw [← mul_assoc] at h₂ h₃
      refine ⟨hcoord hj (c := H) ?_ (le_add_of_nonneg_left (by positivity)),
        hcoord hj h₂ (le_add_of_nonneg_right hH₀.le), hcoord hj h₃ (le_add_of_nonneg_right hH₀.le)⟩
      rw [h₁, Int.cast_natCast, Nat.abs_cast]
      exact Nat.floor_le (by positivity))
    (by
      intro y q₀ q₁ q₂ hy h₀ h₁ h₂
      have e₀ : q₀ = H := tendsto_nhds_unique h₀
        ((hfl.mono_left Overlap.hyper_atTop).congr' (hy.mono fun j hj => by
          dsimp only
          rw [hj.1, Int.cast_natCast]))
      have e₁ := limit_le h₁ (hy.mono fun j hj => by
        rw [mul_assoc]
        exact hj.2.1) hru
      have e₂ := limit_le h₂ (hy.mono fun j hj => by
        rw [mul_assoc]
        exact hj.2.2.1) hru
      have e₃ : k = 0 ∨ 2 ^ k * H ≤ 2 * max |q₁| |q₂| := by
        by_cases hk0 : k = 0
        · exact .inl hk0
        · right
          refine ge_of_tendsto ((h₁.abs.max h₂.abs).const_mul 2) ?_
          filter_upwards [hy, hru] with j hj hrj
          have hj' : (0 : ℝ) < r j := by exact_mod_cast hrj
          have hs := hj.2.2.2.resolve_left hk0
          rw [abs_div, abs_div, abs_of_pos hj', max_div_div_right hj'.le, ← mul_div_assoc,
            le_div_iff₀ hj', mul_assoc]
          exact hs
      subst e₀
      obtain ⟨n₁, n₂⟩ := coordinate_ne (p := p) (q₀ := q₀) (q₁ := q₁) (q₂ := q₂) 0
        (by change q₀ ≠ p 0; exact (by linarith : p 0 < q₀).ne')
        (by
          rw [Functional.mirror_zero_coord]
          change q₀ ≠ -p 0
          exact (by linarith : -p 0 < q₀).ne')
      exact ⟨n₁, n₂, hfar k hk q₁ q₂ e₁ e₂ e₃⟩) hδ
  have hzero := face_bound hm hr hp 0
    (Y := fun j => {y | y.1 = 0 ∧ |(y.2.1 : ℝ)| ≤ 2 ^ N * H * r j ∧
      |(y.2.2 : ℝ)| ≤ 2 ^ N * H * r j}) (R := 2 ^ N * H) (B := 0)
    (by
      filter_upwards [hr₀] with j hj y hy
      refine ⟨?_, hcoord hj hy.2.1 le_rfl, hcoord hj hy.2.2 le_rfl⟩
      rw [hy.1, Int.cast_zero, zero_div, abs_zero]
      positivity)
    (by
      intro y q₀ q₁ q₂ hy h₀ h₁ h₂
      have e₀ : q₀ = 0 := tendsto_nhds_unique h₀
        (tendsto_const_nhds.congr' (hy.mono fun j hj => by
          dsimp only
          rw [hj.1, Int.cast_zero, zero_div]))
      subst e₀
      obtain ⟨n₁, n₂⟩ := coordinate_ne (p := p) (q₀ := 0) (q₁ := q₁) (q₂ := q₂) 0
        (by change (0 : ℝ) ≠ p 0; exact hp.ne)
        (by
          rw [Functional.mirror_zero_coord]
          change (0 : ℝ) ≠ -p 0
          exact (neg_neg_of_pos hp).ne')
      exact ⟨n₁, n₂, by rw [hnear, abs_zero]⟩) hδ
  have hall : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ k ∈ Finset.range (N + 1),
      ∀ y ∈ {y : ℤ × ℤ × ℤ | y.1 = (⌊H * r j⌋₊ : ℤ) ∧ InShell (2 ^ k * (H * r j)) k y.2},
        |face ν z a b r h (cell (mesh (r j)) p) (M (cell (mesh (r j)) p)) j 0 (site y)| ≤
          m k + δ :=
    (Finset.eventually_all _).mpr fun k hk => hshell k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  filter_upwards [hall, hzero] with j k₁ k₂
  exact ⟨fun k hk t u hs => k₁ k (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)) (_, t, u) ⟨rfl, hs⟩,
    fun t u ht hu => k₂ (0, t, u) ⟨rfl, ht, hu⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward
end
