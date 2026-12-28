module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Reflect

/-!
# Products of cube functions as admissible tests

A function of separated cubes is replaced by a finite sum of products of one
cube functions, each conditioned on the wall of its double cube. The new
function lives outside the interiors of the double cubes, so it may be tested
against itself and is not larger than the original one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Scaling.Collision (cell)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Current.Lattice.Identify (sampled)
open Current.Lattice.Unique (flip flip_flip)
open scoped Topology RealInnerProductSpace
open Stress.Fixed.Construction.Displacement.Report (wall)
open Stress.Fixed.Construction.WallGate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m n N : ℕ} {p : Fin m → Site}
    {F Z : Observable} {ε : ℝ}

/-- The factor of a product, conditioned on the wall of the double cube. -/
def factor (p : Fin m → Site) (n : ℕ) (Y : Fin N → Fin m → Observable) (s : Fin N) (i : Fin m) :
    Observable := fun σ => wall (2 * n) (Y s i) (QFTInfra.LatticeMaximalCorrelation.translate (p i) σ)

def outer (p : Fin m → Site) (n : ℕ) (Y : Fin N → Fin m → Observable) : Observable :=
  fun σ => ∑ s, ∏ i, factor p n Y s i σ

variable {Y : Fin N → Fin m → Observable}

theorem translate_measurable (x : Site) : Measurable
    (QFTInfra.LatticeMaximalCorrelation.translate x : SpinConfiguration 2 → SpinConfiguration 2) :=
  Measurable.of_eval fun y => measurable_pi_apply (x + y)

theorem wall_unit {X : Observable} (hX : IsUnit X) (k : ℕ) : IsUnit (wall k X) := by
  refine ⟨(hX.bounded.gibbsAverage _).1, fun σ => ?_⟩
  change |gibbsAverage (box (k - 1)) X σ| ≤ 1
  simpa only [gibbsAverage, probReal_univ, mul_one, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := X)
      (μ := (StatisticalMechanics.updateLaw NonGaussian.betaChi (box (k - 1)) σ).toMeasure) (C := 1)
      (Eventually.of_forall fun τ => (Real.norm_eq_abs (X τ)).le.trans (hX.bound τ))

theorem factor_unit (hY : ∀ s i, IsCube (Y s i) n) (s : Fin N) (i : Fin m) :
    IsUnit (factor p n Y s i) := by
  have h := wall_unit (hY s i).unit (2 * n)
  exact ⟨h.measurable.comp (translate_measurable (p i)), fun σ => h.bound _⟩

theorem outer_measurable (hY : ∀ s i, IsCube (Y s i) n) : Measurable (outer p n Y) :=
  Finset.measurable_sum _ fun s _ => Finset.measurable_prod _ fun i _ =>
    (factor_unit hY s i).measurable

theorem outer_bound (hY : ∀ s i, IsCube (Y s i) n) (σ : SpinConfiguration 2) :
    |outer p n Y σ| ≤ N := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => ?_).trans_eq
    (by simp : ∑ _t : Fin N, (1 : ℝ) = N))
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (factor_unit hY t i).bound σ

theorem outer_memLp (hY : ∀ s i, IsCube (Y s i) n) : MemLp (outer p n Y) 2 ν.toMeasure :=
  MemLp.of_bound (outer_measurable hY).aestronglyMeasurable N
    (.of_forall fun σ => outer_bound hY σ)

/-- The conditioned products do not read the interiors of the double cubes. -/
theorem outer_depends (hn : 0 < n) (hp : Spread p n) (hY : ∀ s i, IsCube (Y s i) n) :
    DependsOn (outer p n Y) (beyond p n) := by
  intro σ τ h
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun i _ => ?_
  have hd : DependsOn (wall (2 * n) (Y s i)) (cubeWall (2 * n) : Set Site) :=
    wall_dependsOn (by omega) (hY s i).unit.measurable
      ((hY s i).dep.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))))
  refine hd fun u hu => h (p i + u) fun j => ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hu
  by_cases hij : j = i
  · subst j
    rwa [add_sub_cancel_left]
  · intro h₃
    have h₄ := mem_box_norm.mp h₁
    have h₅ := mem_box_norm.mp (Critical.Cut.box_subset (show 2 * n - 1 ≤ 2 * n by omega) h₃)
    have h₆ := hp i j (Ne.symm hij)
    have h₇ := norm_sub_le (p i + u - p j) u
    rw [show p i + u - p j - u = p i - p j by abel, ← dist_eq_norm] at h₇
    have h₈ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    push_cast at h₄ h₅
    linarith only [h₄, h₅, h₆, h₇, h₈]

theorem word_unit {X : Fin m → Observable} (hX : ∀ i, IsUnit (X i)) : IsUnit (boxWord p X) := by
  refine ⟨Finset.measurable_prod _ fun i _ =>
    (hX i).measurable.comp (translate_measurable (p i)), fun σ => ?_⟩
  rw [boxWord, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (hX i).bound _

theorem word_split (hi : MemLp Z 2 ν.toMeasure) (hF : MemLp F 2 ν.toMeasure)
    {X : Fin N → Fin m → Observable} (hX : ∀ s i, IsUnit (X s i)) :
    (∫ σ, Z σ * (F σ - ∑ s, boxWord p (X s) σ) ∂ν.toMeasure) =
      (∫ σ, Z σ * F σ ∂ν.toMeasure) - ∑ s, ∫ σ, Z σ * boxWord p (X s) σ ∂ν.toMeasure := by
  have h₁ : Integrable (fun σ => Z σ * F σ) ν.toMeasure := hi.integrable_mul hF
  have h₂ (s : Fin N) : Integrable (fun σ => Z σ * boxWord p (X s) σ) ν.toMeasure :=
    hi.integrable_mul (word_unit (hX s)).memLp
  simp only [mul_sub, Finset.mul_sum]
  rw [integral_sub h₁ (integrable_finsetSum _ fun s _ => h₂ s), integral_finsetSum _ fun s _ => h₂ s]

theorem outer_integral (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hp : Spread p n) (hF : IsUnit F)
    (hY : ∀ s i, IsCube (Y s i) n) (hm : Measurable Z) (hi : MemLp Z 2 ν.toMeasure)
    (hz : DependsOn Z (beyond p n)) :
    (∫ σ, Z σ * (F σ - outer p n Y σ) ∂ν.toMeasure) =
      ∫ σ, Z σ * (F σ - ∑ s, boxWord p (Y s) σ) ∂ν.toMeasure := by
  have h₁ := word_split (p := p) hi (hF.memLp (ρ := ν.toMeasure))
    (X := fun s i => wall (2 * n) (Y s i)) fun s i => wall_unit (hY s i).unit _
  have h₂ := word_split (p := p) hi (hF.memLp (ρ := ν.toMeasure)) (X := Y) fun s i => (hY s i).unit
  have h₃ : (∑ s, ∫ σ, Z σ * boxWord p (fun i => wall (2 * n) (Y s i)) σ ∂ν.toMeasure) =
      ∑ s, ∫ σ, Z σ * boxWord p (Y s) σ ∂ν.toMeasure :=
    Finset.sum_congr rfl fun s _ => (wall_word hν hn hp (hY s) ⟨hm, hi.integrable_sq⟩ hz).symm
  exact h₁.trans ((congrArg _ h₃).trans h₂.symm)

/-- The error and the size of the conditioned products. -/
theorem exists_outer (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (hm : 0 < m)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ p : Fin m → Site, Spread p n → ∀ F : Observable, IsUnit F →
      DependsOn F {x | ∃ i, x - p i ∈ box n} →
        ∃ Y : Fin N → Fin m → Observable, (∀ s i, IsCube (Y s i) n) ∧
          (∀ Z : Observable, Measurable Z → MemLp Z 2 ν.toMeasure → DependsOn Z (beyond p n) →
            |∫ σ, Z σ * (F σ - outer p n Y σ) ∂ν.toMeasure| ≤ ε * size ν.toMeasure Z) ∧
          size ν.toMeasure (outer p n Y) ≤ size ν.toMeasure F + ε := by
  obtain ⟨N, hN⟩ := finite_products hν ht hm hε
  refine ⟨N, ?_⟩
  filter_upwards [hN, eventually_gt_atTop 0] with n h hn p hp F hF hd
  obtain ⟨Y, hY, hZ⟩ := h p hp F hF hd
  have hword (Z : Observable) (hm : Measurable Z) (hi : MemLp Z 2 ν.toMeasure)
      (hz : DependsOn Z (beyond p n)) :
      |∫ σ, Z σ * (F σ - outer p n Y σ) ∂ν.toMeasure| ≤ ε * size ν.toMeasure Z := by
    rw [outer_integral hν hn hp hF hY hm hi hz]
    exact hZ Z ⟨hm, hi.integrable_sq⟩ hz
  refine ⟨Y, hY, hword, self_test (outer_memLp hY) hF.memLp hε.le ?_⟩
  exact hword _ (outer_measurable hY) (outer_memLp hY) (outer_depends hn hp hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble
end
