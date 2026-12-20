module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyLocal

/-! The exterior retains every non-interior bond tape, including crossing
bonds, and all local matchings outside the region. A finite family of
these coordinates is sufficient to read the entire interface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory ProbabilityTheory

abbrev ExteriorIndex (S : Finset Site) :=
  {e : LatticeBond // e ∉ internalBonds S} ⊕ {x : Site // x ∉ S}

def ExteriorValue (S : Finset Site) : ExteriorIndex S → Type
  | .inl _ => BondTape
  | .inr _ => SitePair

instance exteriorValueSpace (S : Finset Site) (i : ExteriorIndex S) :
    MeasurableSpace (ExteriorValue S i) :=
  match i with
  | .inl _ => inferInstanceAs (MeasurableSpace BondTape)
  | .inr _ => inferInstanceAs (MeasurableSpace SitePair)

instance exteriorValueCountable (S : Finset Site) (i : ExteriorIndex S) :
    Countable (ExteriorValue S i) := by
  cases i
  · exact inferInstanceAs (Countable BondTape)
  · exact inferInstanceAs (Countable SitePair)

instance exteriorValueSingleton (S : Finset Site) (i : ExteriorIndex S) :
    MeasurableSingletonClass (ExteriorValue S i) := by
  cases i
  · exact inferInstanceAs (MeasurableSingletonClass BondTape)
  · exact inferInstanceAs (MeasurableSingletonClass SitePair)

abbrev Exterior (S : Finset Site) := ∀ i, ExteriorValue S i

abbrev ExteriorWindow {S : Finset Site} (F : Finset (ExteriorIndex S)) :=
  ∀ i : ↥F, ExteriorValue S i.val

variable {S : Finset Site} {F : Finset (ExteriorIndex S)}

def readExterior (S : Finset Site) (ω : Network) : Exterior S
  | .inl e => ω.1 e.val
  | .inr x => ω.2 x.val

theorem measurable_readExterior (S : Finset Site) : Measurable (readExterior S) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | inl e => exact (measurable_pi_apply e.val).comp measurable_fst
  | inr x => exact (measurable_pi_apply x.val).comp measurable_snd

def readWindow (F : Finset (ExteriorIndex S)) (ω : Network) :
    ExteriorWindow F × Region S S :=
  (F.restrict (π := ExteriorValue S) (readExterior S ω),readRegion S S ω)

theorem measurable_readWindow (F : Finset (ExteriorIndex S)) : Measurable (readWindow F) :=
  ((F.measurable_restrict (X := ExteriorValue S)).comp (measurable_readExterior S)).prodMk
    (measurable_readRegion S S)

def crossingIndex (S : Finset Site) (e : ↥(outsideBonds S S)) : ExteriorIndex S :=
  .inl ⟨e.val,(Finset.mem_sdiff.mp e.property).2⟩

def interfaceFields (S : Finset Site) : Finset (ExteriorIndex S) :=
  Finset.univ.image (crossingIndex S)

theorem crossingIndex_mem (S : Finset Site) (e : ↥(outsideBonds S S)) :
    crossingIndex S e ∈ interfaceFields S := Finset.mem_image_of_mem _ (Finset.mem_univ e)

def windowInterface (h : interfaceFields S ⊆ F) (u : ExteriorWindow F) : Interface S :=
  fun e => u ⟨crossingIndex S e,h (crossingIndex_mem S e)⟩

theorem measurable_windowInterface (h : interfaceFields S ⊆ F) :
    Measurable (windowInterface h) := measurable_of_countable _

theorem windowInterface_readWindow (h : interfaceFields S ⊆ F) (ω : Network) :
    windowInterface h (readWindow F ω).1 = readInterface S ω := rfl

def exteriorInterface (S : Finset Site) (u : Exterior S) : Interface S :=
  fun e => u (crossingIndex S e)

theorem measurable_exteriorInterface (S : Finset Site) : Measurable (exteriorInterface S) :=
  Measurable.of_eval fun e => measurable_pi_apply (crossingIndex S e)

theorem exteriorInterface_readExterior (S : Finset Site) (ω : Network) :
    exteriorInterface S (readExterior S ω) = readInterface S ω := rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
