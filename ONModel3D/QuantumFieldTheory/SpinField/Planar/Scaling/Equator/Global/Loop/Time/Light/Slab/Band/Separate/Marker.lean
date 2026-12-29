module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Separate

/-! # Separation for the sixteen shifted band readings -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open UniqueCFT.Entropy
open Word (incidentSites)

namespace Marks

variable {n L R : ℕ} {j : Fin 2} {a : Sweep.Site} {M : Marks n}

/-- The simultaneous band readings after independent changes of their origins. -/
def shifted (M : Marks n) (L : ℕ) (a : Sweep.Site) (u : Chess.Slot → ℤ)
    (dt : Mark → ℤ) (v : Mark → Sweep.Site) (i : Mark) : Plate.Event n :=
  (M.event L a u i).move (dt i) (v i 0) (v i 1)

/-- The shifted readings satisfy the hypotheses of the ordinary and angled
section estimates whenever equal cut times come from the same time cell. -/
theorem separated (hp : Facing j L R a M.X.s M.Y.s) (hR : 2 ≤ R) (hL : 64*R ≤ L)
    (u : Chess.Slot → ℤ) (dt : Mark → ℤ) (v : Mark → Sweep.Site)
    (hv : ∀ i k, |v i k| ≤ (R:ℤ))
    (ht : ∀ i i', ((M.shifted L a u dt v i).time : ZMod (markerPeriod L).val) =
      ((M.shifted L a u dt v i').time : ZMod (markerPeriod L).val) →
      i.1.2.2 = i'.1.2.2) :
    let T := markerPeriod L
    let E := M.shifted L a u dt v
    (∀ i, Set.InjOn ((E i).pose.reduce T T) ↑(E i).probe.region) ∧
      ∀ i i', i ≠ i' → ((E i).time : ZMod T.val) = ((E i').time : ZMod T.val) →
        Disjoint ((E i).probe.region.image ((E i).pose.reduce T T))
          ((E i').probe.region.image ((E i').pose.reduce T T)) := by
  have hpos : 0 < L := by omega
  refine hp.sections hR hL (markerPeriod L) (markerPeriod_val hpos)
    (M.shifted L a u dt v) v hv ?_ ?_ ht
  · intro i
    change (M.event L a u i).probe.region ⊆
      if i.2 then incidentSites M.Y.s else incidentSites M.X.s
    rw [event_region]
    cases i.2 <;> exact Finset.Subset.rfl
  · intro i z k
    change ((M.event L a u i).pose.move ![v i 0, v i 1]).atSite z k = _
    rw [Plate.Pose.atSite_move, event_pose, Pi.add_apply, markerPose_atSite]
    fin_cases k <;> rfl

/-- The same separation holds with the two spatial axes exchanged. -/
theorem separated_swap (hp : Facing j L R a M.X.s M.Y.s) (hR : 2 ≤ R) (hL : 64*R ≤ L)
    (u : Chess.Slot → ℤ) (dt : Mark → ℤ) (v : Mark → Sweep.Site)
    (hv : ∀ i k, |v i k| ≤ (R:ℤ))
    (ht : ∀ i i', ((M.shifted L a u dt v i).time : ZMod (markerPeriod L).val) =
      ((M.shifted L a u dt v i').time : ZMod (markerPeriod L).val) →
      i.1.2.2 = i'.1.2.2) :
    let T := markerPeriod L
    let E := fun i => (M.shifted L a u dt v i).swap
    (∀ i, Set.InjOn ((E i).pose.reduce T T) ↑(E i).probe.region) ∧
      ∀ i i', i ≠ i' → ((E i).time : ZMod T.val) = ((E i').time : ZMod T.val) →
        Disjoint ((E i).probe.region.image ((E i).pose.reduce T T))
          ((E i').probe.region.image ((E i').pose.reduce T T)) := by
  obtain ⟨hinj,hsep⟩ := separated hp hR hL u dt v hv ht
  exact sections_swap (M.shifted L a u dt v) hinj hsep

end Marks
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
