module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Sum.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Data common to every pair of holes at one visit. Only the
source and the logarithmic lengths still vary. The mesh and
prediction thresholds are checked at the smallest allowed hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open Critical Filter Rigid.Special.WallFilter
open Shell (δ)
open scoped Topology

variable {ν : State} {F : Frame} {B C a q l u H G p r d M T L : ℝ}
    {g : Primitive.Control} {S : Shell F.ν B g} {f ω : Point 2 → ℝ}
    {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}

structure PairWindow (F : Frame) {B : ℝ} {g : Primitive.Control}
    (S : Shell F.ν B g) (M a q l C p L : ℝ) : Prop where
  ready : F.Ready S.P l
  chain : F.Chain S.T g.cost a q (g.c*M) l 1
  slow : q ≤ S.σ/2
  time : 0 ≤ M
  signal : exp (-(g.c*M/8)) ≤ a
  inner : exp (-(g.c*M/8)) ≤ l
  smooth : F.ρ ≤ l^2
  large : (S.N:ℝ) ≤ δ*l*exp F.t
  start : S.E.N ≤ Count.inner (exp F.t) l
  scalar : Scalar F.A
  initial : exp (L-F.t) ≤ l
  count : ∀ s, |s| ≤ M/2 → |F.coefficient 1 s| ≤ C*a*exp (2*p*|s|)

structure PairSource (F : Frame) {B : ℝ} {g : Primitive.Control}
    (S : Shell F.ν B g) (M p H G : ℝ) (f ω : Point 2 → ℝ) : Prop where
  source : PositiveSource f B
  holder : 0 ≤ H
  oscillation : ∀ z : Site, ‖F.position z‖ ≤ 1 → ∀ y, dist y (F.position z) ≤ 34*S.μ →
    |f y - f (F.position z)| ≤ H * dist y (F.position z)^S.σ
  length : ∀ z : Site, ‖F.position z‖ ≤ 1 →
    |ω (F.position z)| ≤ M/2 ∧ exp (2*p*|ω (F.position z)|) ≤ G

namespace PairWindow

variable (h : F.PairWindow S M a q l C p L)

include h

theorem interior (hl : l ≤ u) (hu : u ≤ S.μ*r) : F.Interior S u l r := by
  have h₀ := hl.trans hu
  have hr := pos_of_mul_pos_right (h.ready.positive.trans_le h₀) S.fraction.1.le
  have hb := h₀.trans (mul_le_of_le_one_left hr.le
    (S.fraction.2.trans (by unfold δ; norm_num : δ ≤ 1)))
  exact ⟨hu,h₀,h.large.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by unfold δ; norm_num)) (exp_pos _).le),
    h.start.trans (inner_mono F.t hb)⟩

theorem near (hf : F.PairSource S M p H G f ω) (hl : l ≤ u)
    (hu : u ≤ S.μ*r) (hw : S.W*r ≤ 1/8) :
    F.Near S g.cost a q (g.c*M) l u l r H (C*G) f ω := by
  have hi := h.interior hl hu
  have hr := pos_of_mul_pos_right (h.ready.positive.trans_le hi.second) S.fraction.1.le
  have hb := (mul_le_mul_of_nonneg_right S.wide.2 hr.le).trans hw
  have hd : 2*r ≤ 1 := by linarith only [hb,hr]
  have ha : 0 ≤ C*a := by
    have he := h.count 0 (by rw [abs_zero]; exact div_nonneg h.time zero_le_two)
    simpa only [abs_zero,mul_zero,exp_zero,mul_one] using (abs_nonneg _).trans he
  refine ⟨h.chain,h.ready,by linarith only [h.slow,S.reserve,S.holder.1],h.slow,
    mul_nonneg g.rate.le h.time,h.inner,h.signal,h.smooth,hf.source,hf.holder,
    fun z hz => hf.oscillation z (hz.trans hd),?_,⟨hr,by linarith only [hd]⟩,
    ⟨hl,hu⟩,⟨le_rfl,hi.second⟩,hw,hi.large,hi.start⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := hf.length z (hz.trans hd)
  exact (h.count _ h₁).trans ((mul_le_mul_of_nonneg_left h₂ ha).trans_eq (by ring))

end PairWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
