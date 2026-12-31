module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Guide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Comparison
import Mathlib.Tactic.Linarith

/-! Turn the comparison of signed powers into a single estimate
for the whole family of moving charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric Real
open Latitude (widths belt)

structure Drawn (θ d h : ℝ) (g : Chart) (X : ℝ → Set ℂ) : Prop where
  support : Sheet X
  model : ∃ (D : Set ℝ) (f : (ℝ → Prop) → Prop),
    Test D f ∧ (∀ r ∈ widths, ∀ x, x ∈ X r ↔ f (fun u => x ∈ cap (θ,r) d u)) ∧
    ∀ r ∈ widths,
      (∀ u ∈ D, dist (post θ d u r) (g.center r) ≤ 100*h) ∧
      Meets f (fun u => post θ d u r) (size θ d r) (g.start r) ∧
      Meets f (fun u => post θ d u r) (size θ d r) (g.finish r)

variable {θ d h r s C : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}

theorem Drawn.window (hw : Drawn θ d h g X) (hg : Guide g) (hr : Data θ d r) :
    Window (100*h) (g.start r) (g.finish r) (g.radius r) (g.center r) (X r) := by
  obtain ⟨D,f,hf,he,hi⟩ := hw.model
  obtain ⟨hc,hp,hq⟩ := hi r hr.radius
  refine Fan.window hf hc (hg.near r hr.radius) (hg.far r hr.radius) hp hq fun x => ?_
  rw [he r hr.radius,show (fun u => x ∈ cap (θ,r) d u) =
    (fun u => 0 < power (post θ d u r) (size θ d r) x) by
      funext u; exact propext (hr.mem u)]

theorem Drawn.later (hx : Drawn θ d h g X) (hy : Drawn θ d h g Y)
    (hg : Guide g) (hh : 0 < h) (hk : 50000 ≤ C)
    (hr : Data θ d r) (hs : s ∈ widths) {x : ℂ} (he : x ∈ X r)
    (ht : r + C*h*reach (g.start r) (g.finish r) x < s) :
    x ∈ Y s := by
  obtain ⟨D,f,hf,hf',hi⟩ := hy.model
  obtain ⟨hc,hp,hq⟩ := hi r hr.radius
  have hv : Data θ d s := ⟨hr.base,hr.turn,hs⟩
  rw [hf' s hs,show (fun u => x ∈ cap (θ,s) d u) =
    (fun u => 0 < power (post θ d u s) (size θ d s) x) by
      funext u; exact propext (hv.mem u)]
  refine (hx.window hg hr).later hf hc (hg.near r hr.radius) (hg.far r hr.radius)
    hp hq he fun u _ => ?_
  have hl := mul_nonneg hh.le (reach_nonneg (g.start r) (g.finish r) x)
  have hu := mul_le_mul_of_nonneg_right hk hl
  have h₁ : r < s := by linarith only [hl,hu,ht]
  refine le_trans ?_ (hr.motion hv h₁ (hx.support.bounded r hr.radius he) u)
  linarith only [hl,hu,ht]

theorem Steady.mono {α : Type*} [MetricSpace α] {v : ℝ → α} (hm : Steady 20 v)
    (hk : 50000 ≤ C) : Steady C v :=
  fun _ hr _ hs => (hm _ hr _ hs).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hk]) (abs_nonneg _))

theorem sweep (ht : θ ∈ belt) (hd : d ∈ Ioc (0:ℝ) (1/1000))
    (hh : 0 < h) (hk : 50000 ≤ C) (hg : Guide g)
    (hx : Drawn θ d h g X) (hy : Drawn θ d h g Y)
    (hp : ∀ r ∈ widths, X r \ Y r ⊆ side (g.center r) (g.start r) (g.finish r))
    (hq : ∀ r ∈ widths, Y r \ X r ⊆ (side (g.center r) (g.start r) (g.finish r))ᶜ) :
    Sweep C h X Y g := by
  refine ⟨hx.support,hy.support,hg.center.mono hk,hg.start.mono hk,hg.finish.mono hk,
    hg.radius.mono hk,hg.nested,?_,?_⟩
  · intro r hr
    have ho := hx.window hg ⟨ht,hd,hr⟩
    have hi := hy.window hg ⟨ht,hd,hr⟩
    have hw := (hg.size r hr).1
    have hz : 0 ≤ 100*h := by linarith only [hh]
    have hb (x : ℂ) : 40*(100*h)*reach (g.start r) (g.finish r) x ≤
        C*h*reach (g.start r) (g.finish r) x :=
      mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hk hh.le,hh])
        (reach_nonneg ..)
    refine ⟨hg.bound r hr,hg.size r hr,hg.near r hr,hg.far r hr,hg.proper r hr,
      hp r hr,hq r hr,?_,?_⟩
    · exact fun x he => le_trans (he.elim (ho.high hw hz) (hi.high hw hz)) (hb x)
    intro x he
    by_cases hm : x ∈ X r
    · exact (hi.low hw hz fun hn => he ⟨hm,hn⟩).trans (hb x)
    exact (ho.low hw hz hm).trans (hb x)
  intro r hr s hs x he hl
  exact ⟨he.elim (fun e => hx.later hx hg hh hk ⟨ht,hd,hr⟩ hs e hl)
    (fun e => hy.later hx hg hh hk ⟨ht,hd,hr⟩ hs e hl),
    he.elim (fun e => hx.later hy hg hh hk ⟨ht,hd,hr⟩ hs e hl)
    (fun e => hy.later hy hg hh hk ⟨ht,hd,hr⟩ hs e hl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
