module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyCharge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceLocal

/-! Conditional weights for changing a finite part of the network.
All crossing labels are supplied by the interface. Only the internal
bonds and the pairings at the chosen sites are resampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {S : Finset Site} {β : ℝ}

abbrev Interface (S : Finset Site) := ↥(outsideBonds S S) → BondTape

def readInterface (S : Finset Site) (ω : Network) : Interface S :=
  (outsideBonds S S).restrict ω.1

theorem measurable_readInterface (S : Finset Site) : Measurable (readInterface S) :=
  (outsideBonds S S).measurable_restrict.comp measurable_fst

theorem readInterface_congr {ω ω' : Network} (h : ∀ e ∉ internalBonds S, ω'.1 e = ω.1 e) :
    readInterface S ω' = readInterface S ω :=
  funext fun e => h e.val (Finset.mem_sdiff.mp e.property).2

def joinTape (q : Interface S) (u : RegionTape S) : BoxTape S :=
  Sum.elim u q ∘ (internalSplit (Finset.Subset.refl S)).symm

@[simp] theorem joinTape_internal (q : Interface S) (u : RegionTape S) (e : ↥(internalBonds S)) :
    joinTape q u (internalLift (Finset.Subset.refl S) e) = u e := by
  let f := internalSplit (Finset.Subset.refl S)
  change Sum.elim u q (f.symm (f (.inl e))) = u e
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem joinTape_outside (q : Interface S) (u : RegionTape S) (e : ↥(outsideBonds S S)) :
    joinTape q u (outsideLift S S e) = q e := by
  let f := internalSplit (Finset.Subset.refl S)
  change Sum.elim u q (f.symm (f (.inr e))) = q e
  rw [Equiv.symm_apply_apply]
  rfl

theorem joinTape_read (S : Finset Site) (ω : Network) :
    joinTape (readInterface S ω) (readRegion S S ω).1 = (incidentBonds S).restrict ω.1 := by
  funext e
  obtain ⟨i,rfl⟩ := (internalSplit (Finset.Subset.refl S)).surjective e
  cases i with
  | inl i => exact joinTape_internal _ _ i
  | inr i => exact joinTape_outside _ _ i

theorem boxSiteTape_read (S : Finset Site) (ω : Network) (x : ↥S) :
    boxSiteTape x (joinTape (readInterface S ω) (readRegion S S ω).1) = siteTape x.val ω.1 := by
  rw [joinTape_read]
  rfl

def LocalValid (q : Interface S) (z : Region S S) : Prop :=
  (∀ x c, siteFlux (boxSiteTape x (joinTape q z.1)) c = 0) ∧
  BoxFits (Finset.Subset.refl S) (joinTape q z.1) z.2

theorem Admissible.localValid {ω : Network} (h : Admissible ω) (S : Finset Site) :
    LocalValid (readInterface S ω) (readRegion S S ω) := by
  rw [LocalValid,joinTape_read]
  exact ⟨fun x c => h.2 x.val c,fun x => h.1 x.val⟩

open scoped Classical in
def localWeight (β : ℝ) (q : Interface S) (z : Region S S) : ℝ :=
  if LocalValid q z then weight (fun _ => β/2) (fun e => (z.1 e).1) * pairFactor z.2 else 0

theorem localWeight_nonneg (hβ : 0 ≤ β) (q : Interface S) (z : Region S S) :
    0 ≤ localWeight β q z := by
  unfold localWeight
  split
  · exact mul_nonneg (weight_nonneg (fun _ => div_nonneg hβ zero_le_two) _) (pairFactor_pos _).le
  · exact le_rfl

theorem localWeight_pos_iff (hβ : 0 < β) (q : Interface S) (z : Region S S) :
    0 < localWeight β q z ↔ LocalValid q z := by
  unfold localWeight
  split
  · rename_i hz
    refine iff_of_true (mul_pos ?_ (pairFactor_pos _)) hz
    exact Finset.prod_pos fun _ _ => div_pos (pow_pos (half_pos hβ) _) (by positivity)
  · rename_i hz
    exact iff_of_false (lt_irrefl _) hz

def localPartition (β : ℝ) (q : Interface S) : ℝ := ∑' z, localWeight β q z

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
