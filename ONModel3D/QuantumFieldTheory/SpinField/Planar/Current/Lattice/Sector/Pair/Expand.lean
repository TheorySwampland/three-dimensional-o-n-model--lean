module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Pair.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Flip

/-!
# Expansion of centered words under the functional

At each index the pairing is linear. Expanding two centered words and
passing to the limit gives the functional on the sums of the words, with
the vacuum means as coefficients.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.LatticeMaximalCorrelation (shift)
open Critical.Interaction hiding radius
open Scaling
open Mesh.Grid (centered)
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open Scaling.Collision (cell)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η g C₀ : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

theorem reading_sum (z : Spacing → Spacing) (n : ℕ) (w v : Functional.Word) :
    reading z n (w + v) = reading z n w * reading z n v := by
  rw [reading, Multiset.map_add, Multiset.prod_add]
  rfl

theorem reading_bond (z : Spacing → Spacing) (n : ℕ) (i : Fin 3) (p : Point 2) :
    reading z n (Functional.bondAt i p) = shift (cell (mesh n) p) (slot z n (.inr i)) := by
  rw [reading, Functional.bondAt, Multiset.map_singleton, Multiset.prod_singleton]
  rfl

theorem reading_bounded (z : Spacing → Spacing) (n : ℕ) (w : Functional.Word) :
    IsBoundedObservable (reading z n w) := by
  obtain ⟨k, l, y, rfl⟩ := exists_letters w
  rw [reading_letters]
  exact Sector.letters_bounded z n l _

/-- The pairing of a separated word converges to the functional. -/
theorem Extremal.reading_tends (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) {w : Functional.Word} (hw : Functional.Separated w) :
    Tendsto (ratio ν a b r h fun j => reading z (r j) w) (hyperfilter ℕ)
      (𝓝 (functional ν z a b r h w)) := by
  obtain ⟨n, l, y, rfl⟩ := exists_letters w
  have hy := (Functional.word_separated l y).mp hw
  let u (j : ℕ) (i : Fin n) := cell (mesh (r j)) (y i)
  have hu : ∀ᶠ j in atTop, ∀ i, ‖real (u j i) - (r j : ℝ) • y i‖ ≤ 1 := by
    filter_upwards [he.radii.eventually_gt_atTop 0] with j hj i
    exact cell_close hj (y i)
  have h₁ := he.moves hν hS hl ht hp l y hy u
    ((positions_tend he.radii hu).mono_left Nat.hyperfilter_le_atTop)
  have hform : (fun j => ∏ i, shift (u j i) (slot z (r j) (l i))) =
      fun j => reading z (r j) (Functional.word l y) := funext fun j => by
    rw [reading_letters, letters_apply]
  rwa [hform] at h₁

/-- The mean of the cluster is the mean of the translated word. -/
theorem cluster_mean (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing)
    (l : Fin m → Fin 2) (y : Config 2 m) (x : Point 2) (n : ℕ) :
    (∫ σ, cluster z l y x n σ ∂ν.toMeasure) =
      ∫ σ, reading z n (Functional.shift x (Functional.word (.inl ∘ l) y)) σ ∂ν.toMeasure := by
  rw [← cluster_reading]
  exact (Stress.Fixed.integral_translate hν (cell (mesh n) x)
    (spins_bounded z n l (offset n y x)).1).symm

theorem cluster_tends (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (l : Fin m → Fin 2)
    {y : Config 2 m} (hy : Function.Injective y) (x : Point 2) :
    Tendsto (fun j => ∫ σ, cluster z l y x (r j) σ ∂ν.toMeasure) atTop
      (𝓝 (means ν z (Functional.word (.inl ∘ l) y))) := by
  have hm := Functional.word_magnetic l y
  have hs : Functional.Separated (Functional.word (.inl ∘ l) y) :=
    (Functional.word_separated _ _).mpr hy
  have h₁ := (Functional.means_tendsto hν hS hl (hm.shift x)
    ((Functional.separated_shift x).mpr hs)).comp he.radii
  rw [(Functional.means_mean hν hS hl).shift _ x hm hs] at h₁
  exact h₁.congr fun j => (cluster_mean hν z l y x (r j)).symm

/-- Two centered factors at one index. -/
theorem ratio_expand (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (r h : ℕ → ℕ)
    (j : ℕ) {B P Q : Observable} (hB : IsBoundedObservable B) (hP : IsBoundedObservable P)
    (hQ : IsBoundedObservable Q) (c d : ℝ) :
    ratio ν a b r h (fun _ => fun σ => B σ * (P σ - c) * (Q σ - d)) j =
      ratio ν a b r h (fun _ => B * P * Q) j - c * ratio ν a b r h (fun _ => B * Q) j -
        d * ratio ν a b r h (fun _ => B * P) j + c * d * ratio ν a b r h (fun _ => B) j := by
  have h₁ := (hB.mul hP).mul hQ
  have h₂ := (hB.mul hQ).smul (-c)
  have h₃ := (hB.mul hP).smul (-d)
  have h₄ := hB.smul (c * d)
  have hform : (fun _ : ℕ => fun σ => B σ * (P σ - c) * (Q σ - d)) = fun _ =>
      B * P * Q + ((-c) • (B * Q) + ((-d) • (B * P) + (c * d) • B)) := by
    funext _ σ
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e₁ := ratio_add ν a b r h (Y := fun _ => B * P * Q)
    (Z := fun _ => (-c) • (B * Q) + ((-d) • (B * P) + (c * d) • B)) (j := j) h₁ (h₂.add (h₃.add h₄))
  have e₂ := ratio_add ν a b r h (Y := fun _ => (-c) • (B * Q))
    (Z := fun _ => (-d) • (B * P) + (c * d) • B) (j := j) h₂ (h₃.add h₄)
  have e₃ := ratio_add ν a b r h (Y := fun _ => (-d) • (B * P))
    (Z := fun _ => (c * d) • B) (j := j) h₃ h₄
  have s₁ := ratio_smul ν a b r h (fun _ => -c) (fun _ => B * Q) j
  have s₂ := ratio_smul ν a b r h (fun _ => -d) (fun _ => B * P) j
  have s₃ := ratio_smul ν a b r h (fun _ => c * d) (fun _ => B) j
  rw [hform, e₁, e₂, e₃, s₁, s₂, s₃]
  ring

/-- The source has mean zero. -/
theorem ratio_one (hν : IsFreeBoundaryState betaChi ν) (a b : ℕ) (r h : ℕ → ℕ) (j : ℕ) :
    ratio ν a b r h (fun _ => 1) j = 0 := by
  have h₁ := ratio_mirror (a := a) (b := b) (r := r) (h := h) hν
    (X := 1) (.of_continuous continuous_const) j
  change ratio ν a b r h (fun _ => 1) j = -ratio ν a b r h (fun _ => 1) j at h₁
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
