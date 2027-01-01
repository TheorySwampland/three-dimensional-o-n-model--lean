module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Conversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Surplus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Template
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Use the projected wall to supply an above-threshold
detector after the period and both widths have been chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open Eliminate (low Label averaged realize)
open Mobius.Table (Outside)
open Mobius.Table.Annular (kit)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Report.Gain.Joining.Spherical.Height (Lift)
open Report.Gain.Joining.Calibration
open Equator.Rigid (normalizedKernel)
open Flow.Slot (table)

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b j : ℕ}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}


open High.Reprice (Range Transport)
open NonGaussian

variable (f : Template s e u y R A b j (averaged s.system s.orthogonal e c) (averaged s.system s.orthogonal e d))

structure Coating (f : Template s e u y R A b j (averaged s.system s.orthogonal e c) (averaged s.system s.orthogonal e d)) (μ θ : Flow.Wide) where
  exponent : ℝ
  price : ℝ
  inner : Flow.Preparation s e (averaged s.system s.orthogonal e c)
  outer : Lift e s (averaged s.system s.orthogonal e d) (min (1/8) (f.frame.ratio.val^(44:ℝ))⁻¹)
  paid : High.Paid (normalizedKernel Q) Δ (kit e (averaged s.system s.orthogonal e c) (averaged s.system s.orthogonal e d)) f.frame.protect
    f.frame.ratio.val f.frame.cost price
  gain : Flow.Grade.Gain f.frame (table f.result)
  eq : gain.a = price
  wide : Real.log gain.a ≤ θ.val - μ.val
  exponent_eq : price * f.frame.ratio.val^3 = f.frame.ratio.val^exponent
  budget : 36 * f.frame.ratio.val^exponent ≤ f.frame.ratio.val^(44:ℝ)
  range : Range Q Δ 3 exponent

variable {f} {μ θ : Flow.Wide} (z : Coating (Q := Q) (Δ := Δ) (R := R) (s := s) (e := e) (u := u) (y := y) (A := A) (b := b) (j := j) (c := c) (d := d) f μ θ)

def Coating.template : Flow.Grade.Template s e u y (R.val/32) (R.val/16) A b j c d z.price :=
  f.priced (s := s) (e := e) (u := u) (y := y) (R := R) (c := c) (d := d) z.inner z.outer z.paid z.gain z.eq

theorem Coating.supplied [FiniteDimensional ℝ (low Q Δ 3)] {a : ℝ} {η : Flow.Wide}
    (hu : 1/3 ≤ a) (hu' : a < 1/2) (hη : η.val ≤ 1/10) :
    ∃ Y : High.Supply κ Q Δ 3 z.exponent a η,
      Nonempty (Transport z.template.result.valid z.template.result.bound z.template.gain Y) :=
  z.template.supplied (by norm_num) z.exponent_eq z.budget z.range (by norm_num) hu hu' hη

theorem Template.coating (f : Template s e u y R A b j (averaged s.system s.orthogonal e c) (averaged s.system s.orthogonal e d))
    (h₁ : Flow.Preparation s e (averaged s.system s.orthogonal e c))
    (h₂ : Lift e s (averaged s.system s.orthogonal e d) (min (1/8) (f.frame.ratio.val^(44:ℝ))⁻¹))
    {δ : ℝ} (hδ : 0 < δ) (hgap : low Q Δ (3+10*δ) = low Q Δ 3)
    (hw : μ.val < θ.val) : Nonempty (Coating (Q := Q) (Δ := Δ) (R := R) (s := s) (e := e) (u := u) (y := y) (A := A) (b := b) (j := j) (c := c) (d := d) f μ θ) := by
  have hb : 4096 ≤ f.frame.ratio.val :=
    f.result.valid.fit.protect.trans f.result.valid.fit.ratio_ge
  obtain ⟨a,v,ha,hd,hv,hε,he,hm,hprice⟩ := surplus hb hδ (sub_pos.mpr hw)
  have hp := High.pay f.result.valid.sound f.frame.cost_pos (zero_lt_one.trans_le hv)
    hprice f.result.bound
  obtain ⟨t,ht⟩ := Flow.Grade.initial (F := f.frame) f.result.valid.sound hv hp f.result.bound
  exact ⟨⟨a,v,h₁,h₂,hp,t,ht,by rw [ht]; exact hε,he,hm,ha,
    3 + 10*δ,by linarith only [hδ],hd,hgap⟩⟩

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {l : Layout hν S p s e u}

theorem Layout.Projected.coating (hl : l.Projected)
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (hw : μ.val < θ.val) : Nonempty (Coating (c := l.c) (d := l.d) (l.first.template y).withPoint μ θ) := by
  refine Template.coating (c := l.c) (d := l.d) _ l.wall.ready.inner ?_ l.positive.1 l.gap hw
  rw [Template.ratio,pow_one]
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
