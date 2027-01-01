module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Compensation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Dual
import Mathlib.Tactic.Linarith

/-! The selected short chart gives one priced stage on the original sequence. The plain reading and its compensated value use the same tuned drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network Filter NonGaussian
open Eliminate (low Label averaged)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite)
open Equator.Rigid (normalizedKernel normalizedLaw Measured axialUnit Growth)
open Report.Gain.Joining.Calibration
open Report.Gain.Joining.Shield.Spectator
open Radial.Magnetic.Word
open High.Reprice (Transport)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {hν : IsFreeBoundaryState betaChi ν} (l : Layout hν S p s e u)
    {μ θ η : Flow.Wide} {a : ℝ} {r : ℕ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}

set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

local notation "ratio₀" => (((3 ^ l.a : ℕ) : ℝ))
local notation "unit₀" => l.first.frame.ends.unit
local notation "b₀" => l.jetBook unit₀
local notation "q₀" => (ratio₀ ^ (-(3 + 6 * l.δ)))

open Flow.Grade (law_agrees law_similar)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
variable [FiniteDimensional ℝ (low Q Δ 3)]
    {z : Coating (c := l.c) (d := l.d) (l.first.template y).withPoint μ θ}
    {X : High.Supply κ Q Δ 3 z.exponent a η}
local notation "leftEnd" => Short.inner hν l.R unit₀ Δ (Flow.Mark.Book.left b₀)
local notation "rightEnd" => Short.outer hν l.R unit₀ Δ (Flow.Mark.Book.right b₀)
local notation "M₀" => Flow.reference (normalizedKernel Q) Δ X.k X.F.protect X.F.ratio.val

attribute [local instance] Layout.short_band

theorem Layout.stage_of (hl : l.Spectators) (hS : IsRawField S) (hp : p ≠ 0)
    (J : Transport z.template.result.valid z.template.result.bound z.template.gain X)
    (hcost : X.F.cost = z.gain.a * l.first.frame.cost)
    (hmark : z.gain.a * q₀ ≤ Flow.markPrice ratio₀) :
    1 ≤ X.F.cost ∧ ∃ (w : Stage hν e leftEnd rightEnd X.F l.R (3^l.a) M₀)
      (c : ℝ), 0 < c ∧ w.Priced X.m.a c ∧ Clock ν S p Q w.clock := by
  obtain ⟨t,ht,g,hg⟩ := hl
  have hd₀ : g.D ≤ X.F.cost := hg.trans
    ((le_mul_of_one_le_left l.first.frame.cost_pos.le z.gain.one).trans_eq hcost.symm)
  have hr : X.F.ratio.val = ratio₀ := by
    change X.F.period ^ X.F.long = _
    rw [J.period,J.long,z.template.period,z.template.long,pow_one]
  have he : X.F.ends = (b₀).ends := J.ends.trans l.first.ends
  have ha : X.F.protect = l.A := J.protect.trans z.template.protect
  let L := Flow.Grade.law (normalizedKernel Q) Δ
  have hL : Flow.Mark.Agrees L (normalizedKernel Q) Δ := law_agrees _ _
  have hsim : Flow.Mark.Similar L := law_similar s.system.geometry.conformal
  have hm : (b₀).Printed L X.m.D.toLinearMap X.F M₀ :=
    Flow.Mark.Book.printed_reference X.valid.fit he X.valid.prints X.valid.linear.dual hL hsim
  obtain ⟨G,hD⟩ : ∃ G : Schedule hν b₀ e l.R X.F.protect (3^l.a) l.M l.C (3+6*l.δ) t,
      G.D = g.D := by
    rw [ha]
    exact ⟨g,rfl⟩
  obtain ⟨w,hw,hd,hq⟩ := G.stage ht hS hp (Meet.Restart.scales s.system.covariance)
    hL (Mobius.Table.symmetric s.system.geometry.conformal) he
    (hL.real_dual X.valid X.m.control.dual') hsim X.valid.fit hr hm
  obtain ⟨c,hc,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((Real.tendsto_exp_atTop.eventually_ge_atTop w.K).and
      (Real.tendsto_exp_atTop.eventually_ge_atTop (X.m.a * expense κ w.L)))).exists
  refine ⟨g.entry.trans hd₀,w,c,hc,⟨X.m.positive,hc.le,h₁,h₂,?_,?_,?_,?_⟩,hw.symm ▸ ht⟩
  · rw [hq]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · rw [hd,hD]
    exact zero_le_one.trans g.entry
  · rw [hd,hD]
    exact hd₀
  rw [hq,J.price,hr]
  exact hmark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
