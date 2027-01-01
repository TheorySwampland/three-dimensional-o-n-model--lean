module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every nonnegative unit test has the common length and source bounds needed on the regularized path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

namespace Ready
include h

include s u

theorem scope (hg : Test 1 x g) (hn : 0 ≤ g)
    (hk : K ≤ R) (hc : depth c ≤ R) (hr : ρ^(-p) ≤ R) :
    Guard.Scope F S w M a q p D l (Chart.price A) R X E (S.P.C^2)
      (profile F w ω) g ω := by
  refine ⟨h.packet,(Chart.price_pos h.optics.price.1).le,h.base,
    Chart.perturb h.optics s u h.packet.test h.room hg hn,?_,h.resources _ hk,h.exchange⟩
  intro t ht
  exact Chart.lengths_bound s u (fun _ => by rw [sub_self,abs_zero]; norm_num)
    ⟨h.packet.exponent.le,by linarith only [h.small]⟩ h.epoch h.widths.domain.2 h.widths.outer
    (by linarith only [mul_le_mul_of_nonneg_right h.range h.packet.depth])
    ((h.enough.trans hk).trans ht) (hc.trans ht) (hr.trans ht)

theorem large_scope (hg : Test 1 x g) (hn : 0 ≤ g) :
    Guard.Scope F S w M a q p D l (Chart.price A) (high K C ρ L c x) X E (S.P.C^2)
      (profile F w ω) g ω := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.region u
  have hv := (h.covers u).1
  exact h.scope u s hg hn ((h.outer_size u).1.trans (h₂.trans hv))
    (h₀.trans (h₁.trans hv)) (h₃.trans (h₂.trans hv))

theorem envelope (hg : Test 1 x g) (hn : 0 ≤ g) (hv : Test.Narrow g) (R : ℝ) :
    Envelope F (schedule S (zero_le_one.trans h.base) (Chart.price_pos h.optics.price.1).le
      (D*R^12) (F.mass (profile F w ω))) (profile F w ω) g (S.P.C^2) := by
  obtain ⟨_,hh,-⟩ := h.packet.common
  have hf := Trial.source_zero (Chart.perturb h.optics s u h.packet.test h.room hg hn)
  exact Trial.envelope (hg.window hn hv hh.ready h.base hf).patch rfl

theorem shifted (hg : Test 1 x g) (hn : 0 ≤ g) (hv : Test.Narrow g) :
    let f := profile F w ω
    let U := high K C ρ L c x
    let h₀ := h.large_scope u s hg hn
    ∀ R ≥ U, Envelope F (schedule S (zero_le_one.trans h₀.amp) h₀.pos
      (D*R^12) (F.mass f)) f g (S.P.C^2) := by
  intro f U h₀ R _
  exact h.envelope u s hg hn hv R

end Ready
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
