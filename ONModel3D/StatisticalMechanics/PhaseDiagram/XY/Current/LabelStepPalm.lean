module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStep
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmMove

/-! The Palm index at a site records the side of departure and the
number of the copy. The successor and its inverse are measurable even
before restricting to valid configurations and actual departures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

def moveAddress (x : Site) : Equiv.Perm Address :=
  Equiv.prodCongr (Equiv.addLeft x) (Equiv.refl _)

theorem moveAddress_apply (x : Site) (p : Address) : moveAddress x p = (x+p.1,p.2) := rfl

theorem isAt_shift (x : Site) (ω : Network) (b : Bool) (p : Address) :
    IsAt (shiftNetwork x ω) b p ↔ IsAt ω b (moveAddress x p) := by
  change Occupied (siteTape p.1 (fun e => ω.1 (x + e.1,e.2))) b p.2 ↔
    Occupied (siteTape (x+p.1) ω.1) b p.2
  rw [siteTape_shift]

theorem moveAddress_cross (x : Site) : Function.Semiconj (moveAddress x) cross cross := by
  intro p
  simp only [moveAddress_apply,cross,add_assoc]

theorem moveAddress_pair (x : Site) (ω : Network) :
    Function.Semiconj (moveAddress x) (pairAddress (shiftNetwork x ω).2) (pairAddress ω.2) :=
  fun _ => rfl

theorem moveAddress_successor (x : Site) (ω : Network) :
    Function.Semiconj (moveAddress x) (successor (shiftNetwork x ω)) (successor ω) := by
  intro p
  rw [successor,moveAddress_pair x ω (cross p),moveAddress_cross x p,successor]

theorem moveAddress_predecessor (x : Site) (ω : Network) :
    Function.Semiconj (moveAddress x) (predecessor (shiftNetwork x ω)) (predecessor ω) := by
  intro p
  rw [predecessor,moveAddress_cross x (pairAddress _ p),moveAddress_pair x ω p,predecessor]

def outgoing (j : Index) : Set Network := {ω | IsAt ω false (0,j)}

theorem measurableSet_outgoing (j : Index) : MeasurableSet (outgoing j) :=
  measurableSet_isAt false (0,j)

theorem mem_addresses_iff (ω : Network) (p : Address) :
    p ∈ Palm.addresses shiftNetwork outgoing ω ↔ IsAt ω false p := by
  change IsAt (shiftNetwork p.1 ω) false (0,p.2) ↔ IsAt ω false p
  rw [isAt_shift,moveAddress_apply,add_zero,Prod.mk.eta]

def nextStep (q : Network × Index) : Address := successor q.1 (0,q.2)

def prevStep (q : Network × Index) : Address := predecessor q.1 (0,q.2)

theorem measurable_nextStep : Measurable nextStep :=
  measurable_from_prod_countable_left fun j => measurable_successor (0,j)

theorem measurable_prevStep : Measurable prevStep :=
  measurable_from_prod_countable_left fun j => measurable_predecessor (0,j)

theorem move_next (ω : Network) (p : Address) :
    Palm.move shiftNetwork nextStep ω p = successor ω p := by
  change moveAddress p.1 (successor (shiftNetwork p.1 ω) (0,p.2)) = _
  rw [moveAddress_successor p.1 ω (0,p.2),moveAddress_apply,add_zero,Prod.mk.eta]

theorem move_prev (ω : Network) (p : Address) :
    Palm.move shiftNetwork prevStep ω p = predecessor ω p := by
  change moveAddress p.1 (predecessor (shiftNetwork p.1 ω) (0,p.2)) = _
  rw [moveAddress_predecessor p.1 ω (0,p.2),moveAddress_apply,add_zero,Prod.mk.eta]

theorem next_leftInvOn (ω : Network) :
    Set.LeftInvOn (Palm.move shiftNetwork prevStep ω) (Palm.move shiftNetwork nextStep ω)
      (Palm.addresses shiftNetwork outgoing ω) := by
  intro p _
  rw [move_prev,move_next,predecessor_successor]

theorem prev_leftInvOn (ω : Network) :
    Set.LeftInvOn (Palm.move shiftNetwork nextStep ω) (Palm.move shiftNetwork prevStep ω)
      (Palm.addresses shiftNetwork outgoing ω) := by
  intro p _
  rw [move_next,move_prev,successor_predecessor]

variable {ω : Network}

theorem next_mapsTo (h : Valid ω) :
    Set.MapsTo (Palm.move shiftNetwork nextStep ω)
      (Palm.addresses shiftNetwork outgoing ω) (Palm.addresses shiftNetwork outgoing ω) := by
  intro p hp
  rw [mem_addresses_iff,move_next]
  exact ((mem_addresses_iff ω p).mp hp).successor h

theorem prev_mapsTo (h : Valid ω) :
    Set.MapsTo (Palm.move shiftNetwork prevStep ω)
      (Palm.addresses shiftNetwork outgoing ω) (Palm.addresses shiftNetwork outgoing ω) := by
  intro p hp
  rw [mem_addresses_iff,move_prev]
  exact ((mem_addresses_iff ω p).mp hp).predecessor h

theorem next_bijOn (h : Valid ω) :
    Set.BijOn (Palm.move shiftNetwork nextStep ω)
      (Palm.addresses shiftNetwork outgoing ω) (Palm.addresses shiftNetwork outgoing ω) :=
  Set.InvOn.bijOn ⟨next_leftInvOn ω,prev_leftInvOn ω⟩ (next_mapsTo h) (prev_mapsTo h)

theorem prev_bijOn (h : Valid ω) :
    Set.BijOn (Palm.move shiftNetwork prevStep ω)
      (Palm.addresses shiftNetwork outgoing ω) (Palm.addresses shiftNetwork outgoing ω) :=
  Set.InvOn.bijOn ⟨prev_leftInvOn ω,next_leftInvOn ω⟩ (prev_mapsTo h) (next_mapsTo h)

def recenter (ω : Network) (p : Address) : Network × Index := (shiftNetwork p.1 ω,p.2)

theorem recenter_move (δ : Network × Index → Address) (ω : Network) (p : Address) :
    recenter ω (Palm.move shiftNetwork δ ω p) = Palm.reroot shiftNetwork δ (recenter ω p) := by
  simp only [recenter,Palm.move,Palm.reroot,shiftNetwork_add]

theorem recenter_next (ω : Network) :
    Function.Semiconj (recenter ω) (successor ω) (Palm.reroot shiftNetwork nextStep) := by
  intro p
  rw [← move_next,recenter_move]

theorem recenter_prev (ω : Network) :
    Function.Semiconj (recenter ω) (predecessor ω) (Palm.reroot shiftNetwork prevStep) := by
  intro p
  rw [← move_prev,recenter_move]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
