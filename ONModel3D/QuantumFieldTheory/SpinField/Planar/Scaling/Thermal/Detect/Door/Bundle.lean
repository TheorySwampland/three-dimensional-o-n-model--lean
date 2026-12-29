module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The original deletion groups and the auxiliary cuts around insertions
are bounded as one family at half the separation, uniformly in the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K L : Type} {c : ℝ} {n s : ℕ}
  {D : K → Finset LatticeBond} {A : K → Finset Site} {x : L → Site}

private theorem separated (h : 32 * (s : ℝ) ≤ c * n)
    (ha : Pairwise fun i j => ∀ u ∈ A i, ∀ v ∈ A j, c * n ≤ ‖u - v‖)
    (hx : Pairwise fun i j => c * n ≤ ‖x i - x j‖)
    (hd : ∀ k l, ∀ u ∈ A k, c * n ≤ ‖u - x l‖) :
    let B := Sum.elim (fun l => localRim s (x l)) A
    Pairwise fun i j => ∀ u ∈ B i, ∀ v ∈ B j, c * n / 2 ≤ ‖u - v‖ := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hcross (k l) (u) (hu : u ∈ A k) (v) (hv : v ∈ localRim s (x l)) :
      c * n / 2 ≤ ‖u - v‖ := by
    linarith only [hs, h, localRim_le hv, hd k l u hu, norm_sub_le_norm_sub_add_norm_sub u v (x l)]
  intro B i j hij u hu v hv
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have h₁ : ‖u - x i‖ ≤ 5 * (s : ℝ) := localRim_le hu
      have h₂ : ‖v - x j‖ ≤ 5 * (s : ℝ) := localRim_le hv
      rw [norm_sub_rev] at h₁
      linarith only [hs, h, h₁, h₂, hx (show i ≠ j from fun he => hij (he ▸ rfl)),
        norm_sub_le_norm_sub_add_norm_sub (x i) u (x j),
        norm_sub_le_norm_sub_add_norm_sub u v (x j)]
    | inr j =>
      rw [norm_sub_rev]
      exact hcross j i v hv u hu
  | inr i =>
    cases j with
    | inl j => exact hcross i j u hu v hv
    | inr j =>
      have hle := ha (show i ≠ j from fun he => hij (he ▸ rfl)) u hu v hv
      linarith only [hs,h,hle]

theorem bundle (ht : Current.BoundedTwist) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ (K L : Type) [Fintype K] [Fintype L] (n s : ℕ),
      1 ≤ s → 32 * (s : ℝ) ≤ c * n →
      ∀ (D : K → Finset LatticeBond) (A : K → Finset Site) (x : L → Site),
        (∀ k, ∀ e ∈ D k, e.1 ∈ A k ∧ target e ∈ A k) →
        (∀ k, A k ⊆ box (100 * n)) →
        (Pairwise fun i j => ∀ u ∈ A i, ∀ v ∈ A j, c * n ≤ ‖u - v‖) →
        (Pairwise fun i j => c * n ≤ ‖x i - x j‖) →
        (∀ k l, ∀ u ∈ A k, c * n ≤ ‖u - x l‖) →
        (∫ σ, (∏ l, factor β ν (localCut s (x l)) σ) *
          (∏ k, factor β ν (D k) σ) ∂ν.toMeasure) ≤ C ^ Fintype.card (L ⊕ K) := by
  let d := 200 / c + 1
  have hd' : 0 ≤ d := by unfold d; positivity
  obtain ⟨C,hC,h⟩ := factors_separated ht hd'
  refine ⟨C,hC,?_⟩
  intro β ν hν K L _ _ n s hs hgap D A x he hm ha hx hd
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hr : 0 < c * n / 2 := by linarith
  let G := Sum.elim (fun l => localCut s (x l)) D
  let B := Sum.elim (fun l => localRim s (x l)) A
  let p := Sum.elim x (fun _ : K => (0 : Site))
  have hi (k) (e) (h : e ∈ G k) : e.1 ∈ B k ∧ target e ∈ B k := by
    cases k with
    | inl l => exact localCut_ends hs (x l) _ h
    | inr i => exact he i e h
  have hu (k) (u) (hh : u ∈ B k) : ‖u - p k‖ ≤ d * (c * n / 2) := by
    have hscale : d * (c * n / 2) = 100 * n + c * n / 2 := by
      unfold d
      field_simp
      ring
    rw [hscale]
    cases k with
    | inl l =>
      have h₁ : ‖u - x l‖ ≤ 5 * (s : ℝ) := localRim_le hh
      change ‖u - x l‖ ≤ _
      linarith [Nat.cast_nonneg (α := ℝ) n]
    | inr i =>
      change ‖u - 0‖ ≤ _
      rw [sub_zero]
      have h₁ := Critical.mem_box_norm.mp (hm i hh)
      push_cast at h₁
      linarith
  have hh := h β ν hν (L ⊕ K) _ hr G B p hi hu (separated hgap ha hx hd)
  simpa only [Fintype.prod_sum_type, G, Sum.elim_inl, Sum.elim_inr] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end
