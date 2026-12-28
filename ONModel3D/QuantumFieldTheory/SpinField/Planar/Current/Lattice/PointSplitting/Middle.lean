module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First

/-!
# Predictions of the symmetric bonds

Both bonds lie in a box of the length of the pair. At radii larger than
a fixed multiple of this length they keep the inverse square bound of one
bond, with a constant independent of the pair.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement.Posterior (Costs costs)
open Stress.Fixed.Gap.Screen.Flow
  (atom atom_local BoundedPrediction Predictions prediction_sum push_prediction)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → move
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem unit_mem (i : Fin 3) : (Pi.single i 1 : Site) ∈ box 1 :=
  mem_box_norm.mpr (by simp [Pi.norm_single])

theorem ends_mem (ξ : Site) (i : Fin 3) : ξ - Pi.single i 1 ∈ box (reach ξ + 1) := by
  refine mem_box_norm.mpr ((norm_sub_le _ _).trans ?_)
  have h₁ := mem_box_norm.mp (mem_reach ξ)
  have h₂ := mem_box_norm.mp (unit_mem i)
  push_cast at h₂ ⊢
  linarith only [h₁, h₂]

theorem middle_bounded (ξ : Site) (i : Fin 3) : IsBoundedObservable (middle ξ i) :=
  ((atom_local i).bounded.add ((atom_local i).bounded.translate _)).smul _

theorem middle_local (ξ : Site) (i : Fin 3) :
    DependsOn (middle ξ i) (box (reach ξ + 1) : Set Site) := by
  intro σ τ h
  have hb {x : Site} {r : ℕ} (hr : r ≤ reach ξ + 1) (hx : x ∈ box r) : σ x = τ x :=
    h x (Cut.box_subset hr hx)
  rw [middle_cross, middle_cross, hb (Nat.zero_le _) (zero_mem_box 0),
    hb (Nat.le_add_left 1 _) (unit_mem i), hb le_rfl (ends_mem ξ i),
    hb (Nat.le_succ _) (mem_reach ξ)]

theorem centered_bounded (ξ : Site) (t : Point 2) : IsBoundedObservable (centered ξ t) := by
  rw [show centered ξ t = fun σ => ∑ i, (t i • middle ξ i) σ by
    funext σ; exact Finset.sum_apply σ _ _]
  exact IsBoundedObservable.sum _ fun i => (middle_bounded ξ i).smul _

theorem centered_local (ξ : Site) (t : Point 2) :
    DependsOn (centered ξ t) (box (reach ξ + 1) : Set Site) := by
  intro σ τ h
  simp only [centered, Finset.sum_apply, Pi.smul_apply, middle_local ξ _ h]

theorem residual_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site)
    (t : Point 2) : IsBoundedObservable (residual ν ξ t) :=
  (pair_bounded ν ξ).sub (centered_bounded ξ t)

theorem residual_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site)
    (t : Point 2) : DependsOn (residual ν ξ t) (box (reach ξ + 1) : Set Site) := by
  intro σ τ h
  have hp := pair_local ν ξ fun x hx => h x (Cut.box_subset (Nat.le_succ _) hx)
  simp only [residual, Pi.sub_apply, hp, centered_local ξ t h]

/-- One constant for all long pairs and all three directions. -/
theorem middle_prediction (ht : BoundedTwist) (hB : BoundedPrediction) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ ξ : Site, N ≤ reach ξ → ∀ (i : Fin 3) (k : ℕ),
      8 * reach ξ ≤ k → (k : ℝ) ^ 2 * prediction (middle ξ i) k ≤ B := by
  obtain ⟨b, C, A, hc⟩ := costs ht
  obtain ⟨E, hE, he⟩ := hB
  obtain ⟨D, hD, hd⟩ := predictionComparison ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp hd
  have hC := hc.pos
  refine ⟨E + 16 * (D * (C * E)), by positivity, max (max b N) 2, ?_⟩
  intro ξ hξ i k hk
  have hb : b ≤ reach ξ := (le_max_left _ _).trans ((le_max_left _ _).trans hξ)
  have hn : N ≤ reach ξ := (le_max_right _ _).trans ((le_max_left _ _).trans hξ)
  have h2 : 2 ≤ reach ξ := (le_max_right _ _).trans hξ
  let r := k / 3
  have hr : 2 * reach ξ ≤ r := by dsimp only [r]; omega
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hkr : (k : ℝ) ≤ 4 * r := by exact_mod_cast (by omega : k ≤ 4 * r)
  have h₀ : (k : ℝ) ^ 2 * prediction (atom i) k ≤ E := he k k le_rfl i
  have hx : ξ - Pi.single i 1 ∈ box r := Cut.box_subset (by omega) (ends_mem ξ i)
  have hl : DependsOn (fun σ => atom i (move (ξ - Pi.single i 1) σ))
      (box (3 * r) : Set Site) := by
    intro σ τ h
    have hh {x : Site} (hx : x ∈ box (reach ξ + 1)) : σ x = τ x :=
      h x (Cut.box_subset (by omega) hx)
    change atom i (move _ σ) = atom i (move _ τ)
    rw [atom_cross, atom_cross]
    have h₁ : σ (ξ - Pi.single i 1 + 0) = τ (ξ - Pi.single i 1 + 0) :=
      hh (by rw [add_zero]; exact ends_mem ξ i)
    have h₂ : σ (ξ - Pi.single i 1 + Pi.single i 1) = τ (ξ - Pi.single i 1 + Pi.single i 1) :=
      hh (by rw [sub_add_cancel]; exact Cut.box_subset (Nat.le_succ _) (mem_reach ξ))
    simp only [move, h₁, h₂]
  have h₁ : prediction (fun σ => atom i (move (ξ - Pi.single i 1) σ)) k ≤
      D * (C * prediction (atom i) r) :=
    (hN (3 * r) (by omega) _ ((atom_local i).bounded.translate _) hl k (by omega)).trans
      (mul_le_mul_of_nonneg_left (push_prediction hc (by omega) hx
        ((atom_local i).mono (by omega))) hD.le)
  have h₂ : (k : ℝ) ^ 2 * prediction (fun σ => atom i (move (ξ - Pi.single i 1) σ)) k ≤
      16 * (D * (C * E)) := by
    calc
      _ ≤ (4 * (r : ℝ)) ^ 2 * (D * (C * prediction (atom i) r)) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hkr 2) h₁ (prediction_nonneg _ _)
          (by positivity)
      _ = 16 * (D * (C * ((r : ℝ) ^ 2 * prediction (atom i) r))) := by ring
      _ ≤ _ := by gcongr; exact he r r le_rfl i
  rw [middle, prediction_smul, abs_of_nonneg (by norm_num)]
  have hs := prediction_add_le (atom_local i).bounded
    ((atom_local i).bounded.translate (ξ - Pi.single i 1)) k
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg (k : ℝ))
  rw [mul_add] at hm
  have hp : 0 ≤ (k : ℝ) ^ 2 * prediction (atom i + fun σ =>
      atom i (move (ξ - Pi.single i 1) σ)) k := mul_nonneg (sq_nonneg _) (prediction_nonneg _ _)
  rw [mul_left_comm]
  linarith only [hm, h₀, h₂, hp]

theorem centered_prediction {B : ℝ} {ξ : Site} {k : ℕ}
    (hb : ∀ i, (k : ℝ) ^ 2 * prediction (middle ξ i) k ≤ B) (t : Point 2) :
    (k : ℝ) ^ 2 * prediction (centered ξ t) k ≤ (∑ i, |t i|) * B := by
  refine (mul_le_mul_of_nonneg_left (prediction_sum (T := Finset.univ)
    (F := fun i => t i • middle ξ i) (fun i _ => (middle_bounded ξ i).smul _) k)
    (sq_nonneg _)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [prediction_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
