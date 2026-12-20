module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.PercolationLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BridgeMiddle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BridgeBetween

/-! The two single-colour bridge events and the finite cut condition,
scalar-phase §3.3 and §4.4. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

def Spans (S : Finset Site) (e : LatticeBond) : Prop := e.1 ∈ S ↔ target e ∉ S

def EvenLine (ω : Line) : Prop :=
  ∀ (S : Finset Site) (e : LatticeBond), Spans S e → ω e = 1 →
    ∃ f : LatticeBond, Spans S f ∧ f ≠ e ∧ ω f ≠ 0

def Red (e : LatticeBond) : Set Net :=
  {ω | ω.1 e = 1 ∧ ω.2 e = 0 ∧ Mark (network ω) e.1 (target e)}

def Blue (e : LatticeBond) : Set Net :=
  {ω | ω.1 e = 0 ∧ ω.2 e = 1 ∧ Mark (network ω) e.1 (target e)}

private theorem measurableSet_colours (e : LatticeBond) (a b : Digit) :
    MeasurableSet {ω : Net | ω.1 e = a ∧ ω.2 e = b ∧ Mark (network ω) e.1 (target e)} :=
  (((measurable_pi_apply e).comp (measurable_fst : Measurable (@Prod.fst Line Line)))
    (measurableSet_singleton a)).inter
  ((((measurable_pi_apply e).comp (measurable_snd : Measurable (@Prod.snd Line Line)))
    (measurableSet_singleton b)).inter (measurableSet_mark e.1 (target e)))

theorem measurableSet_red (e : LatticeBond) : MeasurableSet (Red e) :=
  measurableSet_colours e 1 0

theorem measurableSet_blue (e : LatticeBond) : MeasurableSet (Blue e) :=
  measurableSet_colours e 0 1

theorem red_shift (z : Site) (e : LatticeBond) :
    shiftNet z ⁻¹' Red e = Red (moveEdge z e) := by
  ext ω
  simp only [Red, Set.mem_preimage, Set.mem_ofPred_eq, mark_shift, moveEdge_target]
  rfl

theorem blue_shift (z : Site) (e : LatticeBond) :
    shiftNet z ⁻¹' Blue e = Blue (moveEdge z e) := by
  ext ω
  simp only [Blue, Set.mem_preimage, Set.mem_ofPred_eq, mark_shift, moveEdge_target]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
