module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStep
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmIntegral

/-! Each numbered copy has two permanent half-edge addresses. Both read
the same pair of directions. The positive side is the reference address,
while the first direction identifies the actual departure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

/-- Test whether the copy number at the given half-edge exists. -/
def CopyExists (ω : Network) (p : Address) : Prop :=
  p.2.2 < (ω.1 (sideBond p.1 p.2.1)).1

/-- The default at a missing copy has no effect on either root measure. -/
def tapeEntry (u : BondTape) (k : ℕ) : Bool × Bool :=
  if h : k < u.1 then u.2 ⟨k,h⟩ else (true,true)

def copyAt (ω : Network) (p : Address) : Bool × Bool :=
  tapeEntry (ω.1 (sideBond p.1 p.2.1)) p.2.2

theorem measurable_copyAt (p : Address) : Measurable (fun ω => copyAt ω p) :=
  (measurable_of_countable (fun u : BondTape => tapeEntry u p.2.2)).comp
    ((measurable_pi_apply (sideBond p.1 p.2.1)).comp measurable_fst)

theorem copyAt_cross (ω : Network) (p : Address) : copyAt ω (cross p) = copyAt ω p := by
  simp only [copyAt,cross,otherIndex,sideBond_other]

theorem copyExists_cross (ω : Network) (p : Address) : CopyExists ω (cross p) ↔ CopyExists ω p := by
  simp only [CopyExists,cross,otherIndex,sideBond_other]

theorem copyAt_shift (ω : Network) (x : Site) (i : Index) :
    copyAt (shiftNetwork x ω) (0,i) = copyAt ω (x,i) := by
  change tapeEntry (siteTape 0 (fun e => ω.1 (x + e.1,e.2)) i.1) i.2 = _
  rw [siteTape_shift,add_zero]
  rfl

theorem copyExists_shift (ω : Network) (x : Site) (i : Index) :
    CopyExists (shiftNetwork x ω) (0,i) ↔ CopyExists ω (x,i) := by
  change i.2 < (siteTape 0 (fun e => ω.1 (x + e.1,e.2)) i.1).1 ↔ _
  rw [siteTape_shift,add_zero]
  rfl

theorem isAt_false_iff (ω : Network) (p : Address) :
    IsAt ω false p ↔ CopyExists ω p ∧ (copyAt ω p).1 = p.2.1.2 := by
  rw [IsAt,occupied_iff]
  constructor
  · rintro ⟨h,he⟩
    change p.2.2 < (ω.1 (sideBond p.1 p.2.1)).1 at h
    exact ⟨h,by rw [copyAt,tapeEntry,dite_eq_left h]; exact he⟩
  · rintro ⟨h,he⟩
    change p.2.2 < (ω.1 (sideBond p.1 p.2.1)).1 at h
    rw [copyAt,tapeEntry,dite_eq_left h] at he
    exact ⟨h,he⟩

/-- Reference roots use the positive side of each bond exactly once. -/
def reference (i : Index) : Set Network := {ω | CopyExists ω (0,i) ∧ i.1.2 = true}

theorem measurableSet_reference (i : Index) : MeasurableSet (reference i) := by
  have h : MeasurableSet {u : BondTape | i.2 < u.1 ∧ i.1.2 = true} := .of_discrete
  have hm : Measurable (fun ω : Network => ω.1 (sideBond 0 i.1)) :=
    (measurable_pi_apply (sideBond 0 i.1)).comp measurable_fst
  exact hm h

theorem mem_reference_iff (ω : Network) (p : Address) :
    p ∈ Palm.addresses shiftNetwork reference ω ↔ CopyExists ω p ∧ p.2.1.2 = true :=
  and_congr_left' (copyExists_shift ω p.1 p.2)

/-- Keep both addresses on a positive arrow and interchange them on a
negative arrow. The reference address is sent to the departure. -/
def departure (ω : Network) (p : Address) : Address :=
  if (copyAt ω p).1 then p else cross p

theorem departure_involutive (ω : Network) : Function.Involutive (departure ω) := by
  intro p
  by_cases h : (copyAt ω p).1 = true
  · simp only [departure,ite_eq_left h]
  · simp only [departure,ite_eq_right h,copyAt_cross,cross_involutive p]

theorem departure_isAt_iff (ω : Network) (p : Address) :
    IsAt ω false (departure ω p) ↔ p ∈ Palm.addresses shiftNetwork reference ω := by
  rw [isAt_false_iff,mem_reference_iff,departure]
  split
  next h => rw [h,eq_comm (a := true)]
  next h =>
    rw [copyExists_cross,copyAt_cross]
    have he : (copyAt ω p).1 = false := Bool.eq_false_iff.mpr h
    change (CopyExists ω p ∧ (copyAt ω p).1 = !p.2.1.2) ↔ _
    rw [he]
    cases p.2.1.2 <;> simp

def departureStep (x : Network × Index) : Address := departure x.1 (0,x.2)

theorem measurable_departureStep : Measurable departureStep := by
  refine measurable_from_prod_countable_left fun i => ?_
  change Measurable (fun ω : Network => if (copyAt ω (0,i)).1 then (0,i) else cross (0,i))
  exact Measurable.ite ((measurable_copyAt (0,i)).fst (measurableSet_singleton true))
    measurable_const measurable_const

theorem move_departure (ω : Network) (p : Address) :
    Palm.move shiftNetwork departureStep ω p = departure ω p := by
  rcases p with ⟨x,i⟩
  simp only [Palm.move,departureStep,departure,copyAt_shift]
  split <;> simp [cross]

/-- The signed red-minus-blue observable at a rooted copy. -/
def rootReading (x : Network × Index) : ℝ := reading (copyAt x.1 (0,x.2))

theorem measurable_rootReading : Measurable rootReading :=
  measurable_from_prod_countable_left fun i =>
    (measurable_of_countable (fun p => (reading p : ℝ))).comp (measurable_copyAt (0,i))

theorem abs_rootReading (x : Network × Index) : |rootReading x| = 1 := by
  unfold rootReading
  generalize copyAt x.1 (0,x.2) = p
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [reading]

theorem rootReading_departure :
    rootReading ∘ Palm.reroot shiftNetwork departureStep = rootReading := by
  funext x
  rcases x with ⟨ω,i⟩
  simp only [Function.comp_apply,rootReading,Palm.reroot,copyAt_shift,Prod.mk.eta,departureStep]
  unfold departure
  split
  · rfl
  · rw [copyAt_cross]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
