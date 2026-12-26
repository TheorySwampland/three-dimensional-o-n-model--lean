module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Mark
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Answer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Fourth

/-! The static inputs for the marked observation estimates of positive/pinch.md.
The third cumulant can be marked on either side of its single-slot unfolding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero

open MeasureTheory Ladder

variable {N : ℕ+}

/-- The scaled zero-field second cumulant. -/
def two (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (s w : ℝ) :
    Matrix ↥(slab s w R) ↥(slab s w R) ℝ :=
  Matrix.of fun x y => zero i j ν R (slab s w R) ![x,y]

/-- The scaled zero-field third cumulant, with one row slot. -/
def three (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (s w : ℝ) :
    Matrix ↥(slab s w R) (↥(slab s w R) × ↥(slab s w R)) ℝ :=
  Matrix.of fun x p => zero i j ν R (slab s w R) ![x,p.1,p.2]

/-- The marked third cumulant and the fourth sum of the second cumulant. -/
def Pinched (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (C : ℝ) : Prop :=
  ∀ s w : ℝ, s ≤ 1 → 1 / R ≤ w → w ≤ 1 →
    (∀ I : Joint.Mark R,
      Schatten.norm 4 (Low.keep (fun x _ => Lift.test (I.label s w) x) (three i j ν R s w)) +
      Schatten.norm 4 (Low.keep (fun _ p => Lift.test (I.label s w) p.1) (three i j ν R s w)) ≤
        C * w^(1/1000:ℝ) * I.size^(9/20:ℝ)) ∧
    ∀ k : ℕ, 2^k ≤ R+1 →
      Low.quad (fun c : Fin (2^k) => Schatten.norm 4
        (Low.keep (fun x _ => Cut.faceCell Cut.slabHeight k x = c) (two i j ν R s w))) ≤
          C * w^(1/1000:ℝ) * ((2:ℝ)^k)^(-(1/32):ℝ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero
end
