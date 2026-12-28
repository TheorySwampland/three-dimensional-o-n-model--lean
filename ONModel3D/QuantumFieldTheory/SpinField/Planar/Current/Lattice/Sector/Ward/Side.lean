module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Normal

/-!
# The four side faces

One tangential coordinate converges to the boundary value of the box, the
other two coordinates stay in the closed face.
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

/-- Both pairs of side faces, along a coordinate with a limit on the boundary. -/
theorem side_faces (hm : Moves ν z a b r h) (hr : Tendsto r atTop atTop) (hp : 0 < p 0)
    (hH : 2 * p 0 ≤ H) (h₁ : 2 * |p 1| ≤ H) (h₂ : 2 * |p 2| ≤ H) {B : ℝ}
    (hside : ∀ s t q, 0 ≤ s → s ≤ H → |t| ≤ 2 ^ N * H → |q| = 2 ^ N * H →
      |functional ν z a b r h (bondAt 1 ![s, q, t] + double p)| ≤ B ∧
        |functional ν z a b r h (bondAt 2 ![s, t, q] + double p)| ≤ B)
    {c : ℕ → ℤ} {κ : ℝ} (hc : Tendsto (fun j => (c j : ℝ) / r j) atTop (𝓝 κ))
    (hκ : |κ| = 2 ^ N * H) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      let V := fun i y => face ν z a b r h (cell (mesh (r j)) p) (M (cell (mesh (r j)) p)) j i y
      ∀ s u : ℤ, 0 ≤ s → (s : ℝ) ≤ H * r j → |(u : ℝ)| ≤ 2 ^ N * H * r j →
        |V 1 (site (s, c j, u))| ≤ B + δ ∧ |V 2 (site (s, u, c j))| ≤ B + δ := by
  have hH₀ : 0 < H := by linarith
  have hr₀ : ∀ᶠ j in atTop, 0 < r j := hr.eventually_gt_atTop 0
  have hru := hyper_le hr₀
  have h2 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
  have hHA : H ≤ 2 ^ N * H := le_mul_of_one_le_left hH₀.le h2
  have hcb : ∀ᶠ j in atTop, |(c j : ℝ) / r j| ≤ 2 ^ N * H + 1 := by
    rw [← hκ]
    exact hc.abs.eventually_le_const (by linarith)
  have hcoord {x : ℤ} {c R : ℝ} {j : ℕ} (hj : 0 < r j) (hx : |(x : ℝ)| ≤ c * r j) (hc : c ≤ R) :
      |(x : ℝ) / r j| ≤ R := by
    have hj' : (0 : ℝ) < r j := by exact_mod_cast hj
    rw [abs_div, abs_of_pos hj', div_le_iff₀ hj']
    exact hx.trans (mul_le_mul_of_nonneg_right hc hj'.le)
  have hpos {x : ℕ → ℤ} {q : ℝ} (hx : Tendsto (fun j => (x j : ℝ) / r j) (hyperfilter ℕ) (𝓝 q))
      (h : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), 0 ≤ x j) : 0 ≤ q :=
    ge_of_tendsto hx (h.mono fun j hj => div_nonneg (by exact_mod_cast hj) (Nat.cast_nonneg _))
  have hs_abs {s : ℤ} {j : ℕ} (h₀ : 0 ≤ s) (h₁ : (s : ℝ) ≤ H * r j) : |(s : ℝ)| ≤ H * r j := by
    rwa [abs_of_nonneg (by exact_mod_cast h₀)]
  have hκp {t : ℝ} (ht : 2 * |t| ≤ H) : κ ≠ t := by
    rintro rfl
    linarith
  have hfirst := face_bound hm hr hp 1
    (Y := fun j => {y | 0 ≤ y.1 ∧ (y.1 : ℝ) ≤ H * r j ∧ y.2.1 = c j ∧
      |(y.2.2 : ℝ)| ≤ 2 ^ N * H * r j}) (R := 2 ^ N * H + 1) (B := B)
    (by
      filter_upwards [hr₀, hcb] with j hj hcj y hy
      refine ⟨hcoord hj (hs_abs hy.1 hy.2.1) (by linarith), ?_,
        hcoord hj hy.2.2.2 (by linarith)⟩
      rw [hy.2.2.1]
      exact hcj)
    (by
      intro y q₀ q₁ q₂ hy k₀ k₁ k₂
      have e₁ : q₁ = κ := tendsto_nhds_unique k₁
        ((hc.mono_left Overlap.hyper_atTop).congr' (hy.mono fun j hj => by
          dsimp only
          rw [hj.2.2.1]))
      have e₀ := hpos k₀ (hy.mono fun j hj => hj.1)
      have e₀' := limit_le k₀ (hy.mono fun j hj => hs_abs hj.1 hj.2.1) hru
      have e₂ := limit_le k₂ (hy.mono fun j hj => hj.2.2.2) hru
      subst e₁
      obtain ⟨n₁, n₂⟩ := coordinate_ne (p := p) (q₀ := q₀) (q₁ := q₁) (q₂ := q₂) 1
        (by change q₁ ≠ p 1; exact hκp h₁)
        (by
          rw [Functional.mirror_ne_coord _ (by decide)]
          change q₁ ≠ p 1
          exact hκp h₁)
      exact ⟨n₁, n₂, (hside q₀ q₂ q₁ e₀ ((le_abs_self _).trans e₀') e₂ hκ).1⟩) hδ
  have hsecond := face_bound hm hr hp 2
    (Y := fun j => {y | 0 ≤ y.1 ∧ (y.1 : ℝ) ≤ H * r j ∧ y.2.2 = c j ∧
      |(y.2.1 : ℝ)| ≤ 2 ^ N * H * r j}) (R := 2 ^ N * H + 1) (B := B)
    (by
      filter_upwards [hr₀, hcb] with j hj hcj y hy
      refine ⟨hcoord hj (hs_abs hy.1 hy.2.1) (by linarith), hcoord hj hy.2.2.2 (by linarith), ?_⟩
      rw [hy.2.2.1]
      exact hcj)
    (by
      intro y q₀ q₁ q₂ hy k₀ k₁ k₂
      have e₂ : q₂ = κ := tendsto_nhds_unique k₂
        ((hc.mono_left Overlap.hyper_atTop).congr' (hy.mono fun j hj => by
          dsimp only
          rw [hj.2.2.1]))
      have e₀ := hpos k₀ (hy.mono fun j hj => hj.1)
      have e₀' := limit_le k₀ (hy.mono fun j hj => hs_abs hj.1 hj.2.1) hru
      have e₁ := limit_le k₁ (hy.mono fun j hj => hj.2.2.2) hru
      subst e₂
      obtain ⟨n₁, n₂⟩ := coordinate_ne (p := p) (q₀ := q₀) (q₁ := q₁) (q₂ := q₂) 2
        (by change q₂ ≠ p 2; exact hκp h₂)
        (by
          rw [Functional.mirror_ne_coord _ (by decide)]
          change q₂ ≠ p 2
          exact hκp h₂)
      exact ⟨n₁, n₂, (hside q₀ q₁ q₂ e₀ ((le_abs_self _).trans e₀') e₁ hκ).2⟩) hδ
  filter_upwards [hfirst, hsecond] with j k₁ k₂
  intro V s u hs hs' hu
  exact ⟨k₁ (s, c j, u) ⟨hs, hs', rfl, hu⟩, k₂ (s, u, c j) ⟨hs, hs', rfl, hu⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward
end
