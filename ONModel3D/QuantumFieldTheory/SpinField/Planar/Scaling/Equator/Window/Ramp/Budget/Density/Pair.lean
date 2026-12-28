module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Family
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall

/-! Apply the pinning comparison on two disjoint pieces of a free
volume. The observations are interior to their respective pieces,
so their comparison laws have normalized positive window densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Stress.Fixed (Observable exterior observe_dependsOn)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (neighbors)

variable {V W Λ : Finset Site} {D T : Bool → Finset Site} {B : ℝ}

theorem side_interior (hi : neighborhood (V ∪ W) ⊆ Λ)
    (hf : WallGate.Family Λ D (swap V W) T) (k : Bool) :
    neighborhood (swap V W k) ⊆ D k := by
  have hs : swap V W k ⊆ D k \ T k := subset_sdiff.mpr ⟨hf.observed k, hf.disjoint k⟩
  exact (subset_inter (neighbors hs) ((neighbors (swap_subset V W k)).trans hi)).trans
    (hf.inside k)

private theorem integral_extension (σ τ : SpinConfiguration 2)
    (F : C(SpinConfiguration 2, ℝ)) (hd : DependsOn F (Λ : Set Site)) :
    (∫ ω, F ω ∂(volumeLaw betaChi Λ 0 σ).toMeasure) =
      ∫ ω, F ω ∂(volumeLaw betaChi Λ 0 τ).toMeasure := by
  rw [integral_volumeLaw, integral_volumeLaw]
  apply congrArg (finiteExpectation (N := 2) betaChi Λ 0)
  funext η
  apply hd
  intro x hx
  simp only [fillRegion, dite_eq_left (show x ∈ Λ from hx)]

private theorem pair_integral (o : ↥Λ) (hf : WallGate.Family Λ D (swap V W) T)
    (hc : ∀ k, WallGate.Cost betaChi (D k) (swap V W k) (T k) (Real.exp B))
    (F : C(Pattern 2 V, ℝ)) (G : C(Pattern 2 W, ℝ))
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ y, 0 ≤ G y) :
    (∫ ω, observe F ω * observe G ω ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure) ≤
      Real.exp (2 * B) *
      (∫ ω, observe F ω ∂(volumeLaw betaChi (D false) 0 (exterior 0)).toMeasure) *
        ∫ ω, observe G ω ∂(volumeLaw betaChi (D true) 0 (exterior 0)).toMeasure := by
  let X : Bool → Observable := fun k => if k then observe G else observe F
  have hx (k : Bool) : Continuous (X k) := by
    cases k
    · exact (observe F).continuous
    · exact (observe G).continuous
  have hp (k : Bool) (ω) : 0 ≤ X k ω := by
    cases k
    · exact hF _
    · exact hG _
  have hd (k : Bool) : DependsOn (X k) (swap V W k : Set Site) := by
    cases k
    · exact observe_dependsOn F
    · exact observe_dependsOn G
  have he := hf.estimate Threshold.betaChi_pos.le o (fun _ => Real.exp_pos B) hc hx hp hd
  simp only [Fintype.prod_bool, X, Bool.false_eq_true, ↓reduceIte,
    mul_comm (observe G _) (observe F _)] at he
  rw [two_mul, Real.exp_add, mul_assoc (Real.exp B * Real.exp B),
    mul_comm (∫ ω, observe F ω ∂(volumeLaw betaChi (D false) 0 (exterior 0)).toMeasure)]
  exact he

theorem pair_split (σ : SpinConfiguration 2) (hi : neighborhood (V ∪ W) ⊆ Λ)
    (hf : WallGate.Family Λ D (swap V W) T) (hB : 0 ≤ B)
    (hc : ∀ k, WallGate.Cost betaChi (D k) (swap V W k) (T k) (Real.exp B)) :
    Nonempty (Split (volumeLaw betaChi Λ 0 σ) V W (2 * B)) := by
  have hd : Disjoint V W := (hf.separated Bool.false_ne_true).mono
    (hf.observed false) (hf.observed true)
  have hu := in_region σ hi
  by_cases hΛ : Λ.Nonempty
  · obtain ⟨x, hx⟩ := hΛ
    have hs (k : Bool) :=
      (in_region (exterior 0) (side_interior hi hf k) _ (Subset.refl _)).window
    refine of_laws hd (hu _ (Subset.refl _)).window (hs false) (hs true) ?_
    intro F G hF hG
    have ha : V ∪ W ⊆ Λ := (subset_neighborhood _).trans hi
    have hl : DependsOn (observe F * observe G) (Λ : Set Site) := by
      intro ω τ he
      exact congrArg₂ (· * ·) (observe_dependsOn F fun x hv => he x (ha (mem_union_left _ hv)))
        (observe_dependsOn G fun x hw => he x (ha (mem_union_right _ hw)))
    exact (integral_extension σ (exterior 0) (observe F * observe G) hl).trans_le
      (pair_integral ⟨x, hx⟩ hf hc F G hF hG)
  · have he : Λ = ∅ := not_nonempty_iff_eq_empty.mp hΛ
    have hj : neighborhood W ⊆ W ∪ ∅ :=
      ((neighbors subset_union_right).trans hi).trans (by rw [he]; exact empty_subset _)
    obtain ⟨s⟩ := energy hu hd hj
    exact ⟨s.raise (by simpa using mul_nonneg zero_le_two hB)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density
end
