module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Average

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! The bounded representative is preserved by spatial inversion.
Pairings are transported in the uncut critical law. -/
open NonGaussian Fixed Fixed.Construction
open Fixed.Construction.Displacement.Odd
open Fixed.Construction.Displacement.Report

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r L : ℕ}
    {B M q : ℝ}

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Fixed.Construction.Visible

variable {F H : Observable} {A D : ℝ}

theorem integral_reflect (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X) :
    (∫ σ, reflect X σ ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure := by
  have hi := integral_signedPermutation (Threshold.reflected hν).1.cubic
    (Equiv.refl _) (fun _ => false) hX.1
  have he : signedPermutation (Equiv.refl _) (direction ∘ fun _ => false) = Neg.neg := by
    funext x i
    simp [signedPermutation, direction]
  rw [he] at hi
  exact hi

theorem reflect_swap (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) :
    (∫ σ, reflect X σ * Y σ ∂ν.toMeasure) =
      ∫ σ, X σ * reflect Y σ ∂ν.toMeasure := by
  have he (σ : SpinConfiguration 2) : (σ ∘ Neg.neg) ∘ Neg.neg = σ :=
    funext fun x => congrArg σ (neg_neg x)
  have hi := integral_reflect hν (hX.mul (hY.reindex Neg.neg))
  simp only [reflect,he] at hi
  exact hi

private theorem neg_mem {x : Site} (hx : x ∈ box r) : -x ∈ box r := by
  simpa using Parity.full.mem hx

theorem reflect_represents (hν : IsFreeBoundaryState betaChi ν)
    (h : Endpoint.Represents ν (box r : Set Site) F X A) :
    Endpoint.Represents ν (box r : Set Site) (reflect F) (reflect X) A := by
  refine ⟨h.continuous.comp (continuous_pi fun x => continuous_apply (-x)),
    fun _ _ he => h.support (fun _ hu => he _ (neg_mem hu)), fun _ => h.bound _,
    h.original.reindex _,fun _ _ he => h.localize (fun _ hu => he _ (neg_mem hu)),?_⟩
  intro Y hy hs
  have hs' : DependsOn (reflect Y) (box r : Set Site)ᶜ := by
    intro σ τ he
    refine hs fun x hx => he (-x) ?_
    exact fun ha => hx (by simpa using neg_mem ha)
  rw [reflect_swap hν (.of_continuous h.continuous) hy,reflect_swap hν h.original hy]
  exact h.equal _ (hy.reindex _) hs'

theorem odd_pair (hν : IsFreeBoundaryState betaChi ν)
    (hf : Endpoint.Represents ν (box r : Set Site) F X A)
    (hh : Endpoint.Represents ν (box L : Set Site)ᶜ H Y D) (hr : r ≤ L) :
    (∫ σ, (F σ - reflect F σ) * H σ ∂ν.toMeasure) =
      (∫ σ, X σ * Y σ ∂ν.toMeasure) - ∫ σ, reflect X σ * Y σ ∂ν.toMeasure := by
  have hd : Disjoint (box r : Set Site) (box L : Set Site)ᶜ :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ (Critical.Cut.box_subset hr h₁)
  have hb : IsBoundedObservable H := .of_continuous hh.continuous
  have hx : IsBoundedObservable F := .of_continuous hf.continuous
  have hy : IsBoundedObservable (reflect F) := hx.reindex _
  simp only [sub_mul]
  rw [integral_sub ((hx.mul hb).integrable _) ((hy.mul hb).integrable _),
    hf.pair hh hd,(reflect_represents hν hf).pair hh hd]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
