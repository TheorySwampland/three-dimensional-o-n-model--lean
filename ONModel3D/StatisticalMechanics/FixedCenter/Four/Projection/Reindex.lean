module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Angles
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Rows

/-! Index the phases by graph vertices or by time layers, then group each branch path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection

open Finset MeasureTheory PhaseDiagram
open Four.Stream (Graph Frame History Profile Center Branch frames radial)
open LeeYang (prior)
open scoped ENNReal

def frameIndex (V E : Type) (m : ℕ) : Source V E (Branch E × Fin m) ≃ Frame V E m where
  toFun
    | .inl (.inl (.inl i)) => (true,.inl (.inl i))
    | .inl (.inl (.inr i)) => (false,.inl (.inl i))
    | .inl (.inr l) => (l.2,.inl (.inr l.1))
    | .inr q => (q.1.2,.inr (q.1.1,q.2))
  invFun
    | (p,.inl (.inl i)) => .inl (.inl (if p then .inl i else .inr i))
    | (p,.inl (.inr e)) => .inl (.inr (e,p))
    | (p,.inr (s,j)) => .inr ((s,p),j)
  left_inv := by
    rintro (((i | i) | l) | q) <;> rfl
  right_inv := by
    rintro ⟨p, ((i | e) | ⟨s,j⟩)⟩ <;> cases p <;> rfl

def tableIndex (V E : Type) : Source V E (Branch E) ≃ Stream.Table V E where
  toFun
    | .inl (.inl (.inl i)) => (true,.inl i)
    | .inl (.inl (.inr i)) => (false,.inl i)
    | .inl (.inr l) => (l.2,.inr (.inl l.1))
    | .inr i => (i.2,.inr (.inr i.1))
  invFun
    | (p,.inl i) => .inl (.inl (if p then .inl i else .inr i))
    | (p,.inr (.inl e)) => .inl (.inr (e,p))
    | (p,.inr (.inr i)) => .inr (i,p)
  left_inv := by
    rintro (((i | i) | l) | q) <;> rfl
  right_inv := by
    rintro ⟨p, (i | (e | s))⟩ <;> cases p <;> rfl

def filmAngles (V E : Type) (m : ℕ) (θ : Frame V E m → Circle) :
    Phases V E × (Branch E → Fin m → Circle) :=
  (((fun i => θ (true,.inl (.inl i)),fun i => θ (false,.inl (.inl i))),
    fun l => θ (l.2,.inl (.inr l.1))),fun i j => θ (i.2,.inr (i.1,j)))

theorem filmAngles_preserving (V E : Type) [Fintype V] [Fintype E] (m : ℕ) :
    MeasurePreserving (filmAngles V E m) (XY.product (Frame V E m))
      ((phases V E).prod (Measure.pi fun _ : Branch E => XY.product (Fin m))) := by
  have h := separate_preserving (frameIndex V E m)
  exact ((MeasurePreserving.id (phases V E)).prod
    (Convert.curry_preserving (Branch E) (Fin m) XY.uniform)).comp h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection
end
