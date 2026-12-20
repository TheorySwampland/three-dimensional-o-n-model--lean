module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallCut

/-! The noncrossing part of the energy splits into two equal-weight
halves. Edges meeting the exterior are evaluated with the same fixed
spin in both copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wall

open scoped Classical

namespace Plane

variable {N : ℕ+} {Λ : Finset Site} (p : Plane) (hs : Stable p.flip Λ)

theorem fill_left (s : Spin N) (σ : Pattern N Λ)
    (η ζ τ : ↥(p.finite hs).side → Spin N) {x : Site} (hx : p.flip x ∉ p.side) :
    fill s Λ ((p.finite hs).stitch σ η ζ) x =
      fill s Λ ((p.finite hs).stitch σ η τ) x :=
  p.fill_eq hs s hx fun _ h => (p.finite hs).stitch_left σ η ζ τ h

theorem fill_right (s : Spin N) (σ : Pattern N Λ)
    (η ζ τ : ↥(p.finite hs).side → Spin N) {x : Site} (hx : x ∉ p.side) :
    fill s Λ ((p.finite hs).stitch σ η ζ) x =
      fill s Λ ((p.finite hs).stitch σ τ ζ) x := by
  have he : p.flip (p.flip x) ∉ p.side := by rwa [p.twice]
  have h := p.fill_left hs s σ ζ η τ he
  rw [← (p.finite hs).stitch_flip,← (p.finite hs).stitch_flip σ τ ζ,
    p.fill_flip,p.fill_flip,Function.comp_apply,Function.comp_apply,p.twice] at h
  exact h

theorem splits_inside (s : Spin N) : (p.finite hs).Splits (p.inside s Λ) := by
  intro σ η ζ
  have he := p.inside_flip hs s ((p.finite hs).stitch σ η ζ)
  rw [(p.finite hs).stitch_flip] at he
  rw [two_mul]
  conv_lhs => rhs; rw [← he]
  simp only [inside,Pressure.energy_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he'
  simp only [bondValue_apply]
  have hm : p.toMirror.SameHalf e.1 (target e) := (Finset.mem_filter.mp he').2
  rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [p.fill_left hs s σ η ζ η ha,p.fill_left hs s σ η ζ η hb,
      p.fill_left hs s σ ζ η ζ ha,p.fill_left hs s σ ζ η ζ hb]
  · rw [p.fill_right hs s σ η ζ ζ ha,p.fill_right hs s σ η ζ ζ hb,
      p.fill_right hs s σ ζ η η ha,p.fill_right hs s σ ζ η η hb,add_comm]

end Plane

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
