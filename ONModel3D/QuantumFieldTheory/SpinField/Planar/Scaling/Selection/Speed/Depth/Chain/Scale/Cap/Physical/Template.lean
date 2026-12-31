module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A calibration with its actual leg unit, lists of coefficients
and period lattice. The placement retains every word in the local cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b j : ℕ}

/-- All identifiers of the template remain visible when the tuning
is normalized by the vacuum and point channels. -/
structure Template (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (R : Spacing) (A : ℝ) (b j : ℕ)
    (c : κ → Label (R.val/32) (R.val/16) →₀ ℝ) (d : κ → Outside →₀ ℝ) where
  frame : Flow.Frame κ
  tuning : Flow.Tuning κ
  period : frame.period = b
  long : frame.long = j
  protect : frame.protect = A
  ends : frame.ends = Flow.Ends.code c d Δ frame.ends.unit
  small : R.val < 1/4096
  placement : ∀ q : ℝ, 1/3 ≤ q → Flow.Slot.Placement frame q
  finer : tuning.finer ≠ 0
  result : Flow.Result s e u y c d frame tuning

namespace Template

variable {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (p : Template s e u y R A b j c d)

theorem ratio : p.frame.ratio.val = ((b^j : ℕ) : ℝ) := by
  change p.frame.period ^ p.frame.long = _
  rw [p.period,p.long,Nat.cast_pow]

def of_result (hR : R.val < 1/4096) (hb : 1 < (b:ℝ)) (hj : j ≠ 0)
    {T K : ℝ} (hT : 0 < T) (l : ℕ) (hK : 0 ≤ K) (N : Flow.Tuning κ) (hn : N.finer ≠ 0)
    (h : Flow.Result s e u y c d ((Flow.configure Δ A c d hb hj hT).frame l K hK) N) :
    Template s e u y R A b j c d := by
  refine ⟨(Flow.configure Δ A c d hb hj hT).frame l K hK,N,rfl,rfl,rfl,rfl,hR,?_,hn,h⟩
  intro q hq
  refine Flow.Slot.placement (Flow.configure Δ A c d hb hj hT) ?_ h.valid.fit hq
  unfold Mobius.Table.unit
  linarith only [hR]

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
