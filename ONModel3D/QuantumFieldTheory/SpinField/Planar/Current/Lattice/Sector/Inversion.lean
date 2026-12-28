module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Axis

/-!
# Quadratic transfer for a reading odd under central inversion

One minus the product of the three coordinate mirrors is a sum of three
terms. Each is one minus a single mirror, applied to a reflected copy of
the reading, so the estimate for one mirror applies.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open scoped Topology

open Stress (direction)

variable {X Z : Observable} {r L : ℕ} {K : ℝ}

/-- Reflection of one coordinate. -/
def turn (i : Fin 3) : Site → Site := (Parity.axial i).point

theorem turn_twice (i : Fin 3) (σ : SpinConfiguration 2) : (σ ∘ turn i) ∘ turn i = σ :=
  funext fun x => congrArg σ ((Parity.axial i).involutive x)

/-- The part which is odd in one mirror. -/
def half (i : Fin 3) (X : Observable) : Observable :=
  (1 / 2 : ℝ) • (X - fun σ => X (σ ∘ turn i))

theorem turn_local (i : Fin 3) (hs : DependsOn X (box r : Set Site)) :
    DependsOn (fun σ => X (σ ∘ turn i)) (box r : Set Site) :=
  fun _ _ he => hs fun _ hx => he _ ((Parity.axial i).mem hx)

theorem turn_prediction (i : Fin 3) (X : Observable) (n : ℕ) :
    prediction (fun σ => X (σ ∘ turn i)) n = prediction X n := by
  have h : turn i = _ := (Parity.axial i).reindex
  rw [h]
  exact prediction_signedPermutation X n _ _

theorem half_test (i : Fin 3) (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) (hn : ∀ σ, X (negate σ) = X σ) :
    Test r (half i X) (single i) := by
  refine test_single ((hb.sub (hb.reindex _)).smul _) ?_ ?_ ?_
  · intro σ τ he
    simp only [half, Pi.smul_apply, Pi.sub_apply, hs he, turn_local i hs he]
  · intro σ
    simp only [half, Pi.smul_apply, Pi.sub_apply, negate_comp, hn]
  · intro σ
    change (1 / 2 : ℝ) * (X (σ ∘ turn i) - X ((σ ∘ turn i) ∘ turn i)) =
      -((1 / 2 : ℝ) * (X σ - X (σ ∘ turn i)))
    rw [turn_twice]
    ring

theorem half_prediction (i : Fin 3) (hb : IsBoundedObservable X) (n : ℕ) :
    prediction (half i X) n ≤ prediction X n := by
  have hc := hb.reindex (turn i)
  have h := prediction_add_le hb (hc.smul (-1)) n
  rw [prediction_smul, turn_prediction, neg_one_smul, ← sub_eq_add_neg] at h
  rw [half, prediction_smul]
  norm_num at h ⊢
  linarith only [h]

theorem turn_all (σ : SpinConfiguration 2) :
    ((σ ∘ turn 2) ∘ turn 1) ∘ turn 0 = σ ∘ Neg.neg := by
  funext x
  refine congrArg σ (funext fun k => ?_)
  fin_cases k <;> simp [turn, Parity.point, Parity.axial]

/-- All three coordinates are reflected. -/
theorem Loses.inversion {N : ℕ} (h : ∀ i, Loses (single i) K N) (hK : 0 ≤ K) (hr : N ≤ r)
    (hb : IsBoundedObservable Z) (hs : DependsOn Z (box r : Set Site))
    (hn : ∀ σ, Z (negate σ) = Z σ) (ho : ∀ σ, Z (σ ∘ Neg.neg) = -Z σ) (hL : r ≤ L) :
    (L : ℝ) ^ 2 * prediction Z L ≤ 3 * K * ((r : ℝ) ^ 2 * prediction Z r) := by
  let Y : Observable := fun σ => Z (σ ∘ turn 0)
  let W : Observable := fun σ => Y (σ ∘ turn 1)
  have hy : IsBoundedObservable Y := hb.reindex _
  have hw : IsBoundedObservable W := hy.reindex _
  have hy' : DependsOn Y (box r : Set Site) := turn_local 0 hs
  have hw' : DependsOn W (box r : Set Site) := turn_local 1 hy'
  have hyn (σ) : Y (negate σ) = Y σ := by simp only [Y, negate_comp, hn]
  have hwn (σ) : W (negate σ) = W σ := by simp only [W, negate_comp, hyn]
  have he : Z = half 0 Z + (half 1 Y + half 2 W) := by
    funext σ
    change Z σ = 1 / 2 * (Z σ - Z (σ ∘ turn 0)) + (1 / 2 * (Z (σ ∘ turn 0) -
      Z ((σ ∘ turn 1) ∘ turn 0)) + 1 / 2 * (Z ((σ ∘ turn 1) ∘ turn 0) -
        Z (((σ ∘ turn 2) ∘ turn 1) ∘ turn 0)))
    rw [turn_all, ho]
    ring
  have hp (i : Fin 3) {X : Observable} (hX : IsBoundedObservable X)
      (hx : DependsOn X (box r : Set Site)) (hxn : ∀ σ, X (negate σ) = X σ)
      (hz : prediction X r = prediction Z r) :
      (L : ℝ) ^ 2 * prediction (half i X) L ≤ K * ((r : ℝ) ^ 2 * prediction Z r) := by
    refine (h i r hr _ (half_test i hX hx hxn) L hL).trans ?_
    rw [← hz]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (half_prediction i hX r)
      (by positivity)) hK
  have hzy : prediction Y r = prediction Z r := turn_prediction 0 Z r
  have h₀ := hp 0 hb hs hn rfl
  have h₁ := hp 1 hy hy' hyn hzy
  have h₂ := hp 2 hw hw' hwn ((turn_prediction 1 Y r).trans hzy)
  have hb₀ := (half_test 0 hb hs hn).bounded
  have hb₁ := (half_test 1 hy hy' hyn).bounded
  have hb₂ := (half_test 2 hw hw' hwn).bounded
  have ht := (prediction_add_le hb₀ (hb₁.add hb₂) L).trans
    (add_le_add_right (prediction_add_le hb₁ hb₂ L) _)
  rw [← he] at ht
  have hq := mul_le_mul_of_nonneg_left ht (sq_nonneg (L : ℝ))
  linarith only [hq, h₀, h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
