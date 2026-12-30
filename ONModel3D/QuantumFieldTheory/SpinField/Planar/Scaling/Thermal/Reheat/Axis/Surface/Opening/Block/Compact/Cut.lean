module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube.Lattice

/-! A finite cut uses the critical angular response as an upper
bound for every coupling in the entire thermal band. The actual
finite laws on the two resulting regions have the original coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open MeasureTheory hiding average
open Stress.Fixed Stress.Fixed.Shell.Joint
open Stress.Fixed.Shell.Delete (cut avg_le)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds)
open Recovery.Block.Compact.Cut (split cut_factor continuous_inner response away ends inside outside thick)
open XY.Current (mem_internal)
open NonGaussian

variable {β : ℝ} {Ω D A B : Finset Site} {C : ℝ}

def cutLaw (β : ℝ) (D : Finset Site) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw β D 0 (exterior 0)

theorem factor (β : ℝ) {F : SpinConfiguration 2 → SpinConfiguration 2 → ℝ}
    (o : ↥Ω) (hD : D ⊆ Ω) (hc : Continuous F.uncurry)
    (ha : ∀ τ, DependsOn (fun σ => F σ τ) (D : Set Site))
    (hb : ∀ σ, DependsOn (F σ) ((Ω \ D : Finset Site) : Set Site)) :
    average (Tube.weight β o (internalBonds Ω \ cut D)) (sample Ω fun σ => F σ σ) =
      ∫ σ, ∫ τ, F σ τ ∂(cutLaw β (Ω \ D)).toMeasure ∂(cutLaw β D).toMeasure := by
  let L (z : ↥Ω → Circle) := fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm z)
  have he : Ω \ D ⊆ Ω := Finset.sdiff_subset
  have hw (A) : Continuous (induced β o A) := continuous_graphWeight _ _ _
  have hf : Continuous fun σ => F σ σ := hc.comp (continuous_id.prodMk continuous_id)
  have hv (σ) : Continuous (F σ) := hc.comp (continuous_const.prodMk continuous_id)
  have hi : DependsOn (fun σ => ∫ τ, F σ τ ∂(cutLaw β (Ω \ D)).toMeasure) (D : Set Site) := by
    intro σ ρ h
    exact integral_congr_ae (.of_forall fun τ => ha τ h)
  refine (split (G := fun z w => F (L z) (L w)) (region_disjoint Finset.sdiff_disjoint.symm)
    (hw D) (hw (Ω \ D)) (cut_factor o hD _) (induced_depends _ _ hD) (induced_depends _ _ he)
    (continuous_sample hf) (fun w => sample_depends hD (ha (L w)))
    (fun z => sample_depends he (hb (L z)))).trans ?_
  refine Eq.trans ?_ (average_induced β o hD (continuous_inner _ hc) hi)
  refine congrArg (average (induced β o D)) (funext fun z => ?_)
  exact average_induced β o he (hv (L z)) (hb (L z))

theorem marginal_bound (ht : Current.BoundedTwist) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (β : ℝ), Detect.Coupling β → ∀ {n : ℕ}, 1 ≤ n → ∀ {A B : Finset Site}, A ⊆ box (M*n) →
      (∀ x ∈ A, ∀ y ∈ B, 4*(n:ℝ) ≤ ‖x-y‖) → ∀ {Ω : Finset Site} (o : ↥Ω) (z : ↥Ω → Circle),
      marginal (region Ω (A ∪ B)) (induced β o Ω) z ≤ C *
        marginal (region Ω (A ∪ B))
          (Tube.weight β o (internalBonds Ω \ cut (thick A (2*n)))) z := by
  obtain ⟨C, hc⟩ := response ht M
  refine ⟨Real.exp (2*C^2), Real.one_le_exp_iff.mpr (by positivity), ?_⟩
  intro β _ n hn A B ha hs Ω o z
  rw [← Tube.weight_internal]
  refine Detect.Tube.marginal_upper_lattice (β := β) o Finset.sdiff_subset (Finset.Subset.refl _) ?_
    (away hn hs) (hc hn ha hs Ω) z
  intro e he
  obtain ⟨hu, hv⟩ := Finset.mem_sdiff.mp he
  exact mem_internal.mp (ends hn (by_contra fun h => hv (Finset.mem_sdiff.mpr ⟨hu, h⟩)))

theorem compare (o : ↥Ω) (hD : D ⊆ Ω) (hA : A ⊆ D) (hB : B ⊆ Ω \ D)
    (hm : ∀ z, marginal (region Ω (A ∪ B)) (induced β o Ω) z ≤
      C * marginal (region Ω (A ∪ B)) (Tube.weight β o (internalBonds Ω \ cut D)) z)
    {F : SpinConfiguration 2 → SpinConfiguration 2 → ℝ} (hc : Continuous F.uncurry)
    (hp : ∀ σ τ, 0 ≤ F σ τ)
    (ha : ∀ τ, DependsOn (fun σ => F σ τ) (A : Set Site))
    (hb : ∀ σ, DependsOn (F σ) (B : Set Site)) :
    (∫ σ, F σ σ ∂(cutLaw β Ω).toMeasure) ≤
      C * ∫ σ, ∫ τ, F σ τ ∂(cutLaw β (Ω \ D)).toMeasure ∂(cutLaw β D).toMeasure := by
  have hu : A ∪ B ⊆ Ω := Finset.union_subset (hA.trans hD) (hB.trans Finset.sdiff_subset)
  have hf : Continuous fun σ => F σ σ := hc.comp (continuous_id.prodMk continuous_id)
  have hs : DependsOn (fun σ => F σ σ) ((A ∪ B : Finset Site) : Set Site) := by
    intro σ τ h
    exact (ha σ fun x hx => h x (Finset.mem_union_left _ hx)).trans
      (hb τ fun x hx => h x (Finset.mem_union_right _ hx))
  have hre := factor β o hD hc (fun τ => (ha τ).mono (Finset.coe_subset.mpr hA))
    (fun σ => (hb σ).mono (Finset.coe_subset.mpr hB))
  rw [← hre]
  refine (average_induced β o (Finset.Subset.refl Ω) hf
    (hs.mono (Finset.coe_subset.mpr hu))).symm.trans_le ?_
  exact avg_le (continuous_graphWeight _ _ _) (continuous_graphWeight _ _ _) hm
    (continuous_sample hf) (fun _ => hp _ _) (sample_depends hu hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact
end
