module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallMotion

/-! On a symmetric finite domain with fixed exterior, separate the
bonds interchanged across the plane from the two closed halves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wall

open scoped Classical

variable {N : ℕ+} {Λ : Finset Site}

namespace Plane

variable (p : Plane)

def finite (hs : Stable p.flip Λ) : Critical.Mirror ↥Λ where
  flip := restrictSite p.twice.bijective hs
  twice x := Subtype.ext (p.twice x.val)
  side := {x | x.val ∈ p.side}
  disjoint x hx := p.disjoint x.val hx
  fixed x hx hy := Subtype.ext (p.fixed x.val hx hy)

theorem fill_flip (hs : Stable p.flip Λ) (s : Spin N) (ω : Pattern N Λ) :
    fill s Λ (ω ∘ (p.finite hs).flip) = fill s Λ ω ∘ p.flip :=
  fill_comp s p.twice.bijective hs ω

theorem energy_flip (hs : Stable p.flip Λ) (s : Spin N) (ω : Pattern N Λ) :
    energy s Λ (ω ∘ (p.finite hs).flip) = energy s Λ ω :=
  energy_comp s p.bonds p.twice.bijective hs ω

theorem fill_eq (hs : Stable p.flip Λ) (s : Spin N) {x : Site}
    (hx : x ∈ p.closedSide) {ω ξ : Pattern N Λ}
    (h : ∀ z, (p.finite hs).flip z ∉ (p.finite hs).side → ω z = ξ z) :
    fill s Λ ω x = fill s Λ ξ x := by
  by_cases hmem : x ∈ Λ
  · simp only [fill,fillRegion,dite_eq_left hmem]
    exact h ⟨x,hmem⟩ hx
  · simp only [fill,fillRegion,dite_eq_right hmem]

theorem readsHalf (hs : Stable p.flip Λ) (s : Spin N) {A : Set Site} {F : SpinConfiguration N → ℝ}
    (hA : A ⊆ p.closedSide) (hd : DependsOn F A) :
    (p.finite hs).ReadsHalf (fun ω => F (fill s Λ ω)) :=
  fun _ _ he => hd fun _ hx => p.fill_eq hs s (hA hx) he

def same (e : LatticeBond) : Prop := p.toMirror.SameHalf e.1 (target e)

def seam (Λ : Finset Site) : Finset LatticeBond :=
  (incidentBonds Λ).filter fun e => ¬ p.same e

def inside (s : Spin N) (Λ : Finset Site) (ω : Pattern N Λ) : ℝ :=
  Pressure.energy N ((incidentBonds Λ).filter p.same) (fill s Λ ω)

theorem continuous_inside (s : Spin N) (Λ : Finset Site) : Continuous (p.inside s Λ) :=
  (Pressure.energy N _).continuous.comp (continuous_fill s Λ)

theorem energy_split (s : Spin N) (Λ : Finset Site) (ω : Pattern N Λ) :
    energy s Λ ω = p.inside s Λ ω +
      ∑ e ∈ p.seam Λ, bondValue N e (fill s Λ ω) := by
  rw [energy,inside,Pressure.energy_apply,Pressure.energy_apply,seam,
    Finset.sum_filter_add_sum_filter_not]

theorem seam_flip {e : LatticeBond} (he : e ∈ p.seam Λ) : p.flip e.1 = target e :=
  (p.separates e).resolve_left (Finset.mem_filter.mp he).2

theorem seam_invariant {e : LatticeBond} (he : e ∈ p.seam Λ) (σ : SpinConfiguration N) :
    bondValue N e (σ ∘ p.flip) = bondValue N e σ := by
  rw [bondValue_apply,bondValue_apply,Function.comp_apply,Function.comp_apply,
    ← p.seam_flip he,p.twice,real_inner_comm]

theorem inside_flip (hs : Stable p.flip Λ) (s : Spin N) (ω : Pattern N Λ) :
    p.inside s Λ (ω ∘ (p.finite hs).flip) = p.inside s Λ ω := by
  have h := p.energy_flip hs s ω
  rw [p.energy_split,p.energy_split,p.fill_flip] at h
  have hseam := Finset.sum_congr (rfl : p.seam Λ = p.seam Λ)
    fun _ he => p.seam_invariant he (fill s Λ ω)
  rw [hseam] at h
  exact add_right_cancel h

end Plane

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
