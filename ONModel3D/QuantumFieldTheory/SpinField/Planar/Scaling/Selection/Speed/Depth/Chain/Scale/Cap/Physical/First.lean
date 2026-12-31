module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Period

/-! The first frame, its weight, and all lattice units are fixed
before the letter channel is chosen. Only the coordinates on the
energy-three eigenspace need to follow the channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite)

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {b : ℕ}

structure First (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (R : Spacing) (A : ℝ) (b : ℕ)
    (c : κ → Label (R.val/32) (R.val/16) →₀ ℝ) (d : κ → Outside →₀ ℝ) where
  frame : Flow.Frame κ
  tuning : Flow.Tuning κ
  period : frame.period = b
  long : frame.long = 1
  protect : frame.protect = A
  ends : frame.ends = Flow.Ends.code c d Δ frame.ends.unit
  small : R.val < 1/4096
  placement : ∀ q : ℝ, 1/3 ≤ q → Flow.Slot.Placement frame q
  finer : tuning.finer ≠ 0
  calibrate : ∀ {r : ℕ} (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)),
    Nonempty (Flow.Result s e u y c d frame tuning)

variable {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {M C δ : ℝ}

def First.template (f : First s e u R A b c d) {r : ℕ}
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)) :
    Template s e u y R A b 1 c d :=
  ⟨f.frame,f.tuning,f.period,f.long,f.protect,f.ends,f.small,f.placement,f.finer,
    Classical.choice (f.calibrate y)⟩

theorem Wall.first (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (h : Wall hν S p s R e c d A M C δ b) (hR : R.val < 1/4096) (hb : 1 < b) :
    Nonempty (First s e u R A b c d) := by
  have := fixedEigen_finite s.system s.orthogonal 3
  let y := stdOrthonormalBasis ℝ (fixedEigen s.system s.orthogonal 3)
  obtain ⟨f⟩ := h.short u y hR hb
  let N : Flow.Tuning κ := {f.tuning with normal := f.result.normal, vacuum := f.result.vacuum}
  refine ⟨⟨f.frame,N,f.period,f.long,f.protect,f.ends,f.small,f.placement,f.finer,?_⟩⟩
  have hr : Flow.Ready s e c d f.frame.protect f.frame.ratio.val := by
    rw [f.protect,f.ratio,pow_one]
    exact h.ready
  intro r z
  exact hr.calibration u z f.result.bound f.result.valid.fit f.result.valid.soft
    f.result.valid.paid f.finer f.result.valid.prints

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
