module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Complete

/-! Feed the ordinary tuning estimates with the consistent microscopic readings and their globally regular dynamics. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp log)
open scoped Classical

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N : ℕ} {R C L : ℝ}

namespace Domain

variable (p : Domain V N R C L)

def tower : Tower V N R C L where
  count i := (p.layer i).count
  Z := p.Z
  P := p.P
  sign i := (p.layer i).sign
  T := p.T
  D := p.D
  regular i hi := by
    rw [T,D,dite_eq_left hi,dite_eq_left hi]
    exact (p.step i hi).regular
  normalized i hi := by
    rw [T,dite_eq_left hi]
    exact (p.step i hi).vanish (p.symmetric i hi)
  slope i hi := by
    rw [D,dite_eq_left hi]
    exact (p.step i hi).slope (p.raw i hi) (p.linear i hi)
  symmetry i hi x hx := by
    rw [T,dite_eq_left hi]
    exact (p.step i hi).symmetry (p.symmetric i hi) hx
  scalar i hi x hx := by
    rcases hi.eq_or_lt with rfl|he
    · rw [P,dite_eq_right (lt_irrefl _)]
      exact p.terminal.transfer hx
    rw [P,dite_eq_left he]
    exact (p.step i he).scalar.scalar hx
  factor _ hi := p.factor hi
  last x hx := by
    rw [Z,Nat.sub_self,read,P,dite_eq_right (lt_irrefl _)]
    exact p.terminal.last hx

theorem initial {F : Type} (U : F → V 0) (Q : F → ℝ) {x : F}
    (hs : U x ∈ p.state 0) (h : (p.layer 0).Z (U x) = Q x) :
    p.tower.Z 0 (U x) = Q x := (p.measured hs).trans h

end Domain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
