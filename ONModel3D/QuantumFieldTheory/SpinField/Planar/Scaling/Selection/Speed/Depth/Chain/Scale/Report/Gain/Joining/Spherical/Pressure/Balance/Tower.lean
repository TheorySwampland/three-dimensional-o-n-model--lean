module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Representative

/-! The pressure scalar and the terminal layer are unchanged. Off the physical
subspace use the actual balanced recursion, so factorization holds on the full ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Domain.Balanced

open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N : ℕ} {R C L : ℝ} {p : Domain V N R C L}
variable (h : p.Balanced)

def read : ℕ → ∀ i, V i → ℝ
  | 0, i, x => (p.layer i).Z x
  | n+1, i, x =>
    if x ∈ p.state i then (p.layer i).Z x
    else exp ((p.layer i).count * p.P i x) * read n (i+1) (h.T i x)

def Z (i : ℕ) := h.read (N-i) i

theorem measured {i : ℕ} {x : V i} (hx : x ∈ p.state i) :
    h.Z i x = (p.layer i).Z x := by
  unfold Z
  cases N-i with
  | zero => rfl
  | succ n => rw [read,ite_eq_left hx]

theorem factor {i : ℕ} (hi : i < N) (x : V i) (hx : ‖x‖ ≤ R+R) :
    h.Z i x = exp ((p.layer i).count * p.P i x) * h.Z (i+1) (h.T i x) := by
  by_cases he : x ∈ p.state i
  · have hc : p.T i x ∈ p.state (i+1) := by
      rw [Domain.T,dite_eq_left hi]
      exact p.carry i hi x he hx
    have hh : h.T i x ∈ p.state (i+1) := h.carry i hi x he hx
    have hf := p.factor hi x hx
    rw [p.measured he,p.measured hc] at hf
    rw [h.measured he,h.measured hh,T,h.agree i hi x he hx]
    exact hf
  unfold Z
  rw [show N-i = (N-(i+1))+1 by omega,read,ite_eq_right he]

def tower : Tower V N R C L where
  count i := (p.layer i).count
  Z := h.Z
  P := p.P
  sign i := (p.layer i).sign
  T := h.T
  D := h.D
  regular := h.regular
  normalized i hi := by
    have hz : p.T i 0 = 0 := p.tower.normalized i hi
    rw [T,Balance.mean,map_zero,hz,map_zero,add_zero,smul_zero]
  slope i hi := by
    rw [h.step i hi]
    exact p.tower.slope i hi
  symmetry := h.spin
  scalar := p.tower.scalar
  factor _ hi := h.factor hi
  last x hx := by
    rw [Z,Nat.sub_self,read]
    have he : p.Z N x = exp ((p.layer N).count * p.P N x) := p.tower.last x hx
    rwa [Domain.Z,Nat.sub_self,Domain.read] at he

theorem initial {F : Type} (U : F → V 0) (Q : F → ℝ) {x : F}
    (hs : U x ∈ p.state 0) (he : (p.layer 0).Z (U x) = Q x) :
    h.tower.Z 0 (U x) = Q x := (h.measured hs).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Domain.Balanced
end
