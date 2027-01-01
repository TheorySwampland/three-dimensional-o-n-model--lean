module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Domain

/-! The pressure recurrence extends readings off the physical subset. On that subset the recurrence follows from the exchange and decoding identities. -/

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

def P (i : ℕ) : V i → ℝ :=
  if h : i < N then (p.layer i).pressure (p.step i h).scalar.a
  else fun x => log ((p.layer i).Z x) / (p.layer i).count

def T (i : ℕ) : V i → V (i+1) :=
  if h : i < N then (p.step i h).transfer else 0

def D (i : ℕ) : V i → V i →L[ℝ] V (i+1) :=
  if h : i < N then (p.step i h).derivative else 0

def read : ℕ → ∀ i, V i → ℝ
  | 0, i, x => (p.layer i).Z x
  | n+1, i, x =>
    if x ∈ p.state i then (p.layer i).Z x
    else exp ((p.layer i).count * p.P i x) * read n (i+1) (p.T i x)

def Z (i : ℕ) := p.read (N-i) i

theorem measured {i : ℕ} {x : V i} (hx : x ∈ p.state i) :
    p.Z i x = (p.layer i).Z x := by
  unfold Z
  cases N-i with
  | zero => rfl
  | succ n => rw [read,ite_eq_left hx]

theorem factor {i : ℕ} (hi : i < N) (x : V i) (hx : ‖x‖ ≤ R+R) :
    p.Z i x = exp ((p.layer i).count * p.P i x) * p.Z (i+1) (p.T i x) := by
  by_cases he : x ∈ p.state i
  · rw [p.measured he,T,dite_eq_left hi,p.measured (p.carry i hi x he hx),P,dite_eq_left hi]
    let c := p.step i hi
    exact c.r.factor (c.scalar.at_real hx) c.scalar.separate c.tracks
      (p.exchange i hi x he hx) (p.decode i hi x he hx) (p.layer i).positive
  unfold Z
  rw [show N-i = (N-(i+1))+1 by omega,read,ite_eq_right he]

end Domain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
