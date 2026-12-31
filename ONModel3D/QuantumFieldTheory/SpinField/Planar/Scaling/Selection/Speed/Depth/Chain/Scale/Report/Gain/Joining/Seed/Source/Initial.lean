module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Band.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Link
import Mathlib.Tactic.Positivity

/-! Constants at the microscopic entrance. The alphabet and width
are fixed before choosing the limit, and all estimates use the same
law and the same potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Filter MeasureTheory Reference
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

structure Controls where
  start : ℕ
  j : ℕ
  k : ℕ
  d : ℝ
  κ : ℝ
  H : ℝ
  C : ℝ
  large : 8 ≤ start
  order : 256 ≤ k
  decay : 0 < d
  floor : 0 < κ
  moment : 1 ≤ H
  cost_le : H ≤ C

namespace Controls

variable (c : Controls)

def tariff (A : Type) [Fintype A] (m : ℕ) : Tariff :=
  Redraw.tariff 64 c.start (3+c.j) (Floor.constant A m c.κ) c.d (Angle.Chart.factor m*c.C)

def rate := c.d/c.k/2

def cost := 2*budget c.H c.d c.k*(1-exp (-c.rate))⁻¹

theorem rate_pos : 0 < c.rate :=
  half_pos (div_pos c.decay (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) c.order)))

theorem exponent (A : Type) [Fintype A] (m : ℕ) : 0 < (c.tariff A m).c :=
  mul_pos (by norm_num : (0:ℝ) < 6) c.decay

theorem nonneg (A : Type) [Fintype A] (m : ℕ) : 0 ≤ (c.tariff A m).K := by
  have hC := zero_le_one.trans (c.moment.trans c.cost_le)
  have hm := Angle.Chart.factor_pos m
  unfold tariff Redraw.tariff
  dsimp only
  positivity

end Controls

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {c : Controls} {p : Letters (Word A m)}
    {ι : Type*} {l : Filter ι} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {e : ∀ i, Experiment (Word A m) (Ω i)}

structure Source (l : Filter ι) (e : ∀ i, Experiment (Word A m) (Ω i)) (c : Controls) : Prop where
  base : ∀ᶠ R : ℕ in atTop, ∀ᶠ i in l, ∃ u L, ∃ b : Tilt.Field (e i) 0 R u L,
    c.κ ≤ b.κ ∧ ∀ j ∈ box R, ∀ a, exp (b.W j a) ∈ Set.Icc (1/2:ℝ) (3/2)
  frames : Windows l e c.start c.j c.d c.C
  energy : Estimates l e c.k c.d c.H

def Origin (c : Controls) (p : Letters (Word A m)) : Prop :=
  let t := c.tariff A m
  ∃ f, Lower p (Floor.constant A m c.κ) ∧ Trace.Strict p ∧
    Trial.Whole p f t.M t.core t.start t.K t.k t.c ∧ Carrier.Decays p c.k c.rate c.cost f

theorem Source.initial [l.NeBot] (h : Source l e c) (hq : Arrives l (fun i => (e i).law) p) :
    Origin c p := by
  have hp := Floor.lower hq c.floor h.base
  have hk := Floor.constant_pos (A := A) c.floor m
  have ha := h.frames.angular c.large (zero_le_one.trans (c.moment.trans c.cost_le))
  obtain ⟨f,hw,hf⟩ := ha.initial le_rfl ((by decide : 1 ≤ 8).trans c.large) c.decay
    c.cost_le c.moment ((by decide : 4 ≤ 256).trans c.order) h.energy hq hp hk
  exact ⟨f,hp,fun S x => (pow_pos hk _).trans_le (hp.entries S x),hw,
    hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
