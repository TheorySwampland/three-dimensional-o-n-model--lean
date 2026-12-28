module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Response

/-! Domination by the product of free laws in every ambient volume
containing the thickened first support and the second support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open MeasureTheory hiding average
open Stress.Fixed.Shell.Delete (cut avg_le)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds)
open NonGaussian

variable {Ω D A B : Finset Site} {C : ℝ}

theorem compare (o : ↥Ω) (hD : D ⊆ Ω) (hA : A ⊆ D) (hB : B ⊆ Ω \ D)
    (hm : ∀ z, marginal (region Ω (A ∪ B)) (induced betaChi o Ω) z ≤
      C * marginal (region Ω (A ∪ B)) (Tube.weight betaChi o (internalBonds Ω \ cut D)) z)
    {F : SpinConfiguration 2 → SpinConfiguration 2 → ℝ} (hc : Continuous F.uncurry)
    (hp : ∀ σ τ, 0 ≤ F σ τ)
    (ha : ∀ τ, DependsOn (fun σ => F σ τ) (A : Set Site))
    (hb : ∀ σ, DependsOn (F σ) (B : Set Site)) :
    (∫ σ, F σ σ ∂(law Ω).toMeasure) ≤
      C * ∫ σ, ∫ τ, F σ τ ∂(law (Ω \ D)).toMeasure ∂(law D).toMeasure := by
  have hu : A ∪ B ⊆ Ω := Finset.union_subset (hA.trans hD) (hB.trans Finset.sdiff_subset)
  have hf : Continuous fun σ => F σ σ := hc.comp (continuous_id.prodMk continuous_id)
  have hs : DependsOn (fun σ => F σ σ) ((A ∪ B : Finset Site) : Set Site) := by
    intro σ τ h
    exact (ha σ fun x hx => h x (Finset.mem_union_left _ hx)).trans
      (hb τ fun x hx => h x (Finset.mem_union_right _ hx))
  have hre := factor o hD hc (fun τ => (ha τ).mono (Finset.coe_subset.mpr hA))
    (fun σ => (hb σ).mono (Finset.coe_subset.mpr hB))
  rw [← hre]
  refine (average_induced betaChi o (Finset.Subset.refl Ω) hf
    (hs.mono (Finset.coe_subset.mpr hu))).symm.trans_le ?_
  exact avg_le (continuous_graphWeight _ _ _) (continuous_graphWeight _ _ _) hm
    (continuous_sample hf) (fun _ => hp _ _) (sample_depends hu hs)

theorem finite (ht : Current.BoundedTwist) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {A B : Finset Site}, A ⊆ box (M*n) →
      (∀ x ∈ A, ∀ y ∈ B, 4*(n:ℝ) ≤ ‖x-y‖) →
      ∀ {Ω : Finset Site}, Ω.Nonempty → thick A (2*n) ⊆ Ω → B ⊆ Ω →
      ∀ F : SpinConfiguration 2 → SpinConfiguration 2 → ℝ, Continuous F.uncurry →
      (∀ σ τ, 0 ≤ F σ τ) →
      (∀ τ, DependsOn (fun σ => F σ τ) (A : Set Site)) →
      (∀ σ, DependsOn (F σ) (B : Set Site)) →
      (∫ σ, F σ σ ∂(law Ω).toMeasure) ≤ C *
        ∫ σ, ∫ τ, F σ τ ∂(law (Ω \ thick A (2*n))).toMeasure ∂(law (thick A (2*n))).toMeasure := by
  obtain ⟨C, hc, hm⟩ := marginal_bound ht M
  refine ⟨C, hc, ?_⟩
  rintro n hn A B ha hs Ω ⟨x,hx⟩ hD hB F
  have hi := (subset_neighborhood A).trans (inside hn)
  have ho : B ⊆ Ω \ thick A (2*n) := fun y hy => Finset.mem_sdiff.mpr
    ⟨hB hy, Finset.disjoint_left.mp (outside hn hs) (subset_neighborhood B hy)⟩
  exact compare ⟨x,hx⟩ hD hi ho (hm hn ha hs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut
end
