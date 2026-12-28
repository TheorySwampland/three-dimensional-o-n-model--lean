module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Frame

/-! The open interior and exterior of a box depend openly on its two corners.
Compact supports therefore work uniformly for nearby corners. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement

open Critical Filter QFTInfra.Foundation StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open scoped Topology

variable {a : ℕ → Spacing} {e : ℕ → Site × Site} {u v : Point 2}

def inside (u v : Point 2) := {x : Point 2 | ∀ i, u i < x i ∧ x i < v i}

def outside (u v : Point 2) := {x : Point 2 | ∃ i, x i < u i ∨ v i < x i}

theorem inside_open :
    IsOpen {p : Point 2 × Point 2 × Point 2 | p.1 ∈ inside p.2.1 p.2.2} := by
  change IsOpen {p : Point 2 × Point 2 × Point 2 |
    ∀ i, p.2.1 i < p.1 i ∧ p.1 i < p.2.2 i}
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_lt ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    ((continuous_apply i).comp continuous_fst)).inter
    (isOpen_lt ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))

theorem outside_open :
    IsOpen {p : Point 2 × Point 2 × Point 2 | p.1 ∈ outside p.2.1 p.2.2} := by
  change IsOpen {p : Point 2 × Point 2 × Point 2 |
    ∃ i, p.1 i < p.2.1 i ∨ p.2.2 i < p.1 i}
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun i => ?_
  exact (isOpen_lt ((continuous_apply i).comp continuous_fst)
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).union
    (isOpen_lt ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
      ((continuous_apply i).comp continuous_fst))

theorem stable {D : Point 2 → Point 2 → Set (Point 2)}
    (hD : IsOpen {p : Point 2 × Point 2 × Point 2 | p.1 ∈ D p.2.1 p.2.2})
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    {K : Set (Point 2)} (hk : IsCompact K) (h : K ⊆ D u v) :
    ∀ᶠ i in atTop, K ⊆ D (location (a i) (e i).1) (location (a i) (e i).2) := by
  have hh : K ×ˢ {(u,v)} ⊆ {p : Point 2 × Point 2 × Point 2 | p.1 ∈ D p.2.1 p.2.2} := by
    rintro ⟨x,p⟩ ⟨hx,hp⟩
    change p = (u,v) at hp
    subst p
    exact h hx
  obtain ⟨U,V,_,hV,hU,hv',hs⟩ := generalized_tube_lemma hk isCompact_singleton hD hh
  filter_upwards [(hu.prodMk_nhds hv).eventually (hV.mem_nhds (hv' rfl))] with i hi
  exact fun x hx => hs (show (x,location (a i) (e i).1,location (a i) (e i).2) ∈ U ×ˢ V
    from ⟨hU hx,hi⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement
end
