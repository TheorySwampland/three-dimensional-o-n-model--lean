module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Markov

/-!
# A net for one cube seen from outside the double cube

Average a function of a cube over the interior of the double cube, in the
free box of four times the size. In mean square, these averages have a
finite net with centers in the same class. Its size does not depend on
the radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology ENNReal

variable {r : ℕ} {X : Observable}

/-- Measurable functions of the cube of radius r with values in [−1, 1]. -/
structure IsCube (X : Observable) (r : ℕ) : Prop where
  unit : IsUnit X
  dep : DependsOn X (box r : Set Site)

theorem IsUnit.bounded {X : Observable} (h : IsUnit X) : IsBoundedObservable X :=
  ⟨h.measurable, 1, h.bound⟩

/-- The average over the interior of the double cube. -/
def veil (r : ℕ) (X : Observable) : Observable := gibbsAverage (box (2 * r - 1)) X

theorem veil_dep (hr : 0 < r) (hX : Measurable X) (hx : DependsOn X (box r : Set Site)) :
    DependsOn (veil r X) (cubeWall (2 * r) : Set Site) :=
  wall_dependsOn (by omega) hX (hx.mono (Finset.coe_subset.mpr (box_mono (by omega))))

/-- The outer part of the free box. -/
def rim (r : ℕ) : Set Site := ↑(box (4 * r) \ box (2 * r - 1))

theorem wall_rim (r : ℕ) : (cubeWall (2 * r) : Set Site) ⊆ rim r :=
  Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff (box_mono (by omega)) (Finset.Subset.refl _))

/-- The joint law of a cube and of the rim has a bounded density. -/
theorem cube_law (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℕ in atTop, ∃ μ ρ : ProbabilityMeasure (SpinConfiguration 2),
      jointLaw (box r) (rim r) id (freeLaw (box (4 * r))) ≤
        ENNReal.ofReal K • (seenLaw (rim r) μ).prod (seenLaw (box r) ρ) := by
  obtain ⟨C, hC, h₁⟩ := inner_gate ht (q := 4) (by norm_num)
  obtain ⟨A, hA, h₂⟩ := outer_gate ht (q := 4) (by norm_num)
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  filter_upwards [eventually_ge_atTop 40] with r hr
  let b := r + r / 2
  have hb₁ : 2 * (r / 2) ≤ r := Nat.mul_div_le r 2
  have hb₂ : r < 2 * (r / 2) + 2 := by omega
  have e₁ : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast hb₁
  have e₂ : (r : ℝ) < 2 * ((r / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hb₂
  have e₃ : (40 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨freeLaw (box (4 * r) \ box b), freeLaw (box b),
    jointLaw_le measurable_id (mul_pos hC hA) fun F H hF hH hf hh => ?_⟩
  exact split_bound (c := 2 * r) (by omega) (by omega) (by omega) hA hC
    (h₁ r b _ (by omega) (by simp only [b]; push_cast; linarith))
    (h₂ (b + 1) (2 * r) _ _ (by omega) (by simp only [b]; push_cast; linarith)
      fun x hx => (Finset.mem_sdiff.mp hx).2) hF hH hf hh

/-- Nets of a uniform size for the averages of one cube. -/
theorem cube_net (ht : Current.BoundedTwist) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ᶠ r : ℕ in atTop, ∃ X : Fin N → Observable, (∀ j, IsCube (X j) r) ∧
      ∀ f : Observable, IsCube f r → ∃ j,
        ∫ σ, veil r (fun τ => f τ - X j τ) σ ^ 2 ∂(freeLaw (box (4 * r))).toMeasure ≤ δ := by
  obtain ⟨K, hK, hk⟩ := cube_law ht
  obtain ⟨N, hN⟩ := joint_net hK.le hδ
  refine ⟨N, ?_⟩
  filter_upwards [hk, eventually_gt_atTop 0] with r ⟨μ, ρ, hle⟩ hr
  have := jointLaw_probability (box r : Set Site) (rim r) measurable_id (freeLaw (box (4 * r)))
  obtain ⟨X, hX, hx⟩ := hN _ _ _ hle
  let X' (j : Fin N) : Observable := X j ∘ reset (box r)
  have hX' (j : Fin N) : IsCube (X' j) r :=
    ⟨⟨(hX j).measurable.comp (reset_measurable _), fun σ => (hX j).bound _⟩,
      fun σ τ he => congrArg (X j) (reset_depends _ he)⟩
  refine ⟨X', hX', fun f hf => ?_⟩
  obtain ⟨j, hj⟩ := hx f hf.unit
  refine ⟨j, ?_⟩
  let g : Observable := fun τ => f τ - X' j τ
  have hg : IsBoundedObservable g := by
    refine ⟨hf.unit.measurable.sub (hX' j).unit.measurable, 2, fun σ => ?_⟩
    have h₁ := hf.unit.bound σ
    have h₂ := (hX' j).unit.bound σ
    exact (abs_sub _ _).trans (by linarith)
  have hgd : DependsOn g (box r : Set Site) := fun σ τ he =>
    congrArg₂ (· - ·) (hf.dep he) ((hX' j).dep he)
  let Y := veil r g
  have hY : IsBoundedObservable Y := hg.gibbsAverage _
  have hYd : DependsOn Y (rim r) := (veil_dep hr hg.1 hgd).mono (wall_rim r)
  have hb := hj Y hY.1 hY.2
  have hm := (joint_measurable (box r : Set Site) (rim r) measurable_id).aemeasurable
    (μ := (freeLaw (box (4 * r))).toMeasure)
  have h₁ := integral_map hm (f := fun z => (f z.2 - X j z.2) * Y z.1)
    (((hf.unit.measurable.comp measurable_snd).sub
      ((hX j).measurable.comp measurable_snd)).mul (hY.1.comp measurable_fst)).aestronglyMeasurable
  have h₂ := integral_map hm (f := fun z => Y z.1 ^ 2)
    ((hY.1.comp measurable_fst).pow_const 2).aestronglyMeasurable
  rw [jointLaw, h₁, h₂] at hb
  simp only [reset_eq hYd, id] at hb
  have hfr (σ : SpinConfiguration 2) : f (reset (box r) σ) = f σ := reset_eq hf.dep σ
  simp only [hfr] at hb
  have hav : ∫ σ, Y σ * Y σ ∂(freeLaw (box (4 * r))).toMeasure =
      ∫ σ, g σ * Y σ ∂(freeLaw (box (4 * r))).toMeasure :=
    average_mul (free_preserved ((Critical.Activation.neighborhood_box _).trans
      (box_mono (by omega)))) hg hY.1 (hY.integrable _) (hYd.mono fun x hx =>
        (Finset.mem_sdiff.mp hx).2)
  have he : ∫ σ, Y σ ^ 2 ∂(freeLaw (box (4 * r))).toMeasure =
      ∫ σ, g σ * Y σ ∂(freeLaw (box (4 * r))).toMeasure := by
    rw [← hav]
    exact integral_congr_ae (.of_forall fun σ => sq (Y σ))
  have hb' : (∫ σ, Y σ ^ 2 ∂(freeLaw (box (4 * r))).toMeasure) ^ 2 ≤
      δ * ∫ σ, Y σ ^ 2 ∂(freeLaw (box (4 * r))).toMeasure := by
    conv_lhs => rw [he]
    exact hb
  have h₀ : 0 ≤ ∫ σ, Y σ ^ 2 ∂(freeLaw (box (4 * r))).toMeasure :=
    integral_nonneg fun σ => sq_nonneg _
  change ∫ σ, Y σ ^ 2 ∂(freeLaw (box (4 * r))).toMeasure ≤ δ
  by_contra! hlt
  nlinarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
