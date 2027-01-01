module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Regular

/-! A physical layer may choose a reflection-invariant representative of
each output measure. The same choice must be used at every subsequent step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Domain

open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N : ℕ} {R C L : ℝ} {p : Domain V N R C L}
structure Balanced (p : Domain V N R C L) where
  flip : ∀ i, V i ≃ₗᵢ[ℝ] V i
  twice : ∀ i, Function.Involutive (flip i)
  commute : ∀ i x, (p.layer i).sign (flip i x) = flip i ((p.layer i).sign x)
  linear : ∀ i < N, ∀ x, flip (i+1) (p.D i 0 x) = p.D i 0 (flip i x)
  carry : ∀ i < N, ∀ x ∈ p.state i, ‖x‖ ≤ R+R →
    Balance.mean (flip i) (flip (i+1)) (p.T i) x ∈ p.state (i+1)
  agree : ∀ i < N, ∀ x ∈ p.state i, ‖x‖ ≤ R+R →
    (p.layer (i+1)).Z (Balance.mean (flip i) (flip (i+1)) (p.T i) x) =
      (p.layer (i+1)).Z (p.T i x)

namespace Balanced

variable (h : p.Balanced)

def T (i : ℕ) := Balance.mean (h.flip i) (h.flip (i+1)) (p.T i)
def D (i : ℕ) := Balance.mean (h.flip i) (Balance.push (h.flip i) (h.flip (i+1))) (p.D i)

theorem regular (i : ℕ) (hi : i < N) : Regular (h.T i) (h.D i) R C :=
  Balance.regular _ _ (p.tower.regular i hi)

theorem step (i : ℕ) (hi : i < N) : h.D i 0 = p.D i 0 := by
  have he : Balance.push (h.flip i) (h.flip (i+1)) (p.D i 0) = p.D i 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [Balance.push_apply,h.linear i hi,h.twice i]
  rw [D,Balance.mean,map_zero,he,← two_smul ℝ,inv_smul_smul₀ (two_ne_zero : (2:ℝ) ≠ 0)]

theorem reflected (i : ℕ) (x : V i) :
    h.flip (i+1) (h.T i x) = h.T i (h.flip i x) := by
  rw [T,Balance.mean,Balance.mean,map_smul,map_add,h.twice (i+1),h.twice i,add_comm (h.flip (i+1) _) _]

theorem reflected_derivative (i : ℕ) (x z : V i) :
    h.flip (i+1) (h.D i x z) = h.D i (h.flip i x) (h.flip i z) := by
  rw [D,Balance.mean,Balance.mean,h.twice i,_root_.smul_apply,_root_.smul_apply,
    _root_.add_apply,_root_.add_apply,Balance.push_apply,Balance.push_apply,h.twice i,
    map_smul,map_add,h.twice (i+1),add_comm (h.flip (i+1) _) _]

theorem spin (i : ℕ) (hi : i < N) (x : V i) (hx : ‖x‖ ≤ R+R) :
    (p.layer (i+1)).sign (h.T i x) = h.T i ((p.layer i).sign x) := by
  have hs (v : V i) (hv : ‖v‖ ≤ R+R) :
      (p.layer (i+1)).sign (p.T i v) = p.T i ((p.layer i).sign v) :=
    p.tower.symmetry i hi v hv
  rw [T,Balance.mean,Balance.mean,map_smul,map_add,hs x hx,h.commute,
    hs (h.flip i x) ((h.flip i).norm_map x |>.trans_le hx),h.commute]

end Balanced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Domain
end
