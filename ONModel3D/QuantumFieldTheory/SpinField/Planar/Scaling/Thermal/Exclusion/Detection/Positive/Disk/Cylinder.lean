module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Information

/-! An open event on the observed plane is exhausted from
within by open events of finite windows. The construction preserves
all upper bounds on the redraw probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open CenterPlane (observed observed_le)
open scoped ENNReal

abbrev Angle := SpinConfiguration 2

def window (n : ℕ) := plane 0 ∩ (box n : Set Site)

def cylinder (s : Set Angle) (n : ℕ) : Set Angle :=
  {σ | ∀ τ : Angle, (∀ i ∈ window n, σ i = τ i) → τ ∈ s}

theorem cylinder_subset (s : Set Angle) (n : ℕ) : cylinder s n ⊆ s :=
  fun _ h => h _ (fun _ _ => rfl)

theorem cylinder_mono (s : Set Angle) : Monotone (cylinder s) := by
  intro i j h σ hσ τ hτ
  refine hσ τ (fun x hx => hτ x ⟨hx.1,?_⟩)
  have hb : x ∈ box i := hx.2
  change x ∈ box j
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc] at hb ⊢
  intro k
  specialize hb k
  omega

theorem cylinder_open {s : Set Angle} (hs : IsOpen s) (n : ℕ) :
    IsOpen (cylinder s n) := by
  let T := {p : Angle × Angle | p.2 ∈ sᶜ} ∩
    ⋂ i ∈ window n, {p : Angle × Angle | p.1 i = p.2 i}
  have ht : IsClosed T := by
    refine (hs.isClosed_compl.preimage continuous_snd).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => ?_)
    exact isClosed_eq ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  have he : cylinder s n = (Prod.fst '' T)ᶜ := by
    ext σ
    simp [T,cylinder,Set.mem_image,Prod.exists]
    constructor
    · intro h x hx
      by_contra! he
      exact hx (h x he)
    intro h x he
    by_contra h'
    obtain ⟨i,hi,hn⟩ := h x h'
    exact hn (he i hi)
  rw [he]
  exact (ht.isCompact.image continuous_fst).isClosed.isOpen_compl

theorem cylinder_observed {s : Set Angle} (hs : IsOpen s) (n : ℕ) :
    MeasurableSet[observed 2 (window n)] (cylinder s n) := by
  refine ⟨(cylinder_open hs n).measurableSet,fun σ τ he => ?_⟩
  exact ⟨fun h t ht => h t (fun x hx => (he x hx).trans (ht x hx)),
    fun h t ht => h t (fun x hx => (he x hx).symm.trans (ht x hx))⟩

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
