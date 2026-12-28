module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile

/-! Physical inputs for a bridge on an enlarged graph with the field vertex erased. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open StatisticalMechanics.PhaseDiagram Decay.Radial
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (level level_pos)
open Scaling.Thermal.Length.Weak.Lower (bad)
open NonGaussian (betaChi)
open NonGaussian.Bridge (response response_nonneg)
open Scaling.Thermal.Length.Weak (ghost reach response_erase erase)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (P : Site → I)
    {β c d ξ H K h f v : ℝ} {s t L : ℕ} {z : Site} {D : Finset Site} {y : I}
    {S : Finset I} {A B : I → Prop} {r : Option I → ℝ}

structure Traits (q : I → ℝ) (β c d : ℝ) (D : Finset Site) (s t : ℕ) (y : I) : Prop where
  bound : 2 * ((bad G q P D s (c * X β s)).card:ℝ) * (s:ℝ)^2 ≤ D.card * (t:ℝ)^2
  upper : ∀ i ∈ D, ∀ v ∈ box (3*s),
    response G q (P i) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-i)
  lower : ∀ i ∈ D, d * mean G q P D y ≤ response G q y (P i)

omit [Fintype I] [DecidableEq I] in
theorem erase_eq (hr : r none = 0) : erase*r = r := by
  funext i
  cases i <;> simp [erase,hr]

theorem erase_response (S : Finset I) (hh : 0 ≤ h) (hr : r none = 0) (i j : I) :
    response (ghost G S hh) r (some i) (some j) = response G (r ∘ some) i j :=
  (congrArg (fun u => response (ghost G S hh) u (some i) (some j))
    (erase_eq hr).symm).trans (response_erase G S hh r i j)

theorem erase_mean (S : Finset I) (hh : 0 ≤ h) (hr : r none = 0) (D : Finset Site) (y : I) :
    mean (ghost G S hh) r (some ∘ P) D (some y) = mean G (r ∘ some) P D y := by
  simp only [mean,Function.comp_apply,erase_response G S hh hr]

theorem erase_good (S : Finset I) (hh : 0 ≤ h) (hr : r none = 0)
    (hp : Traits G P (r ∘ some) β c d D s t y)
    (hl : TwoLabel (ghost G S hh) r (some ∘ P) (some y) D β ξ H z s L t) :
    Good (ghost G S hh) r (some ∘ P) β c d ξ H z D s L t (some y) := by
  refine ⟨?_,?_,?_,hl⟩
  · simpa only [bad,Function.comp_apply,erase_response G S hh hr] using hp.bound
  · simpa only [Function.comp_apply,erase_response G S hh hr] using hp.upper
  · simpa only [erase_mean G P S hh hr,Function.comp_apply,erase_response G S hh hr] using hp.lower

theorem gain_erased (hβ : β ∈ Set.Ioc 0 betaChi) (hq : 0 ≤ r)
    (ht : 1 ≤ t) (hs : 6*t ≤ s) (hL : 6 ≤ L)
    (hc : 0 < c) (hd : 0 < d) (hH : 0 ≤ H) (hz : z ∈ box (2*s))
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hn : 2 * ((L:ℝ)+3)^2 * Critical.slidingConstant * X β t ≤ c/8 * X β s)
    (hh : 0 ≤ h) (hr : r none = 0)
    (hm : Traits G P (r ∘ some) β c d (tile t z) s t y)
    (hl : TwoLabel (ghost G S hh) r (some ∘ P) (some y) (tile t z) β ξ H z s L t)
    (hf : Source.Field G (r ∘ some) y S A B (level β t)
      (K * mean G (r ∘ some) P (tile t z) y))
    (hv : 0 < v) (hv' : v ≤ 1) (hp : 0 < f)
    (hr' : f ≤ level β t * Real.sqrt v)
    (he : ∀ x, B x → response (ghost G S hh) (Source.table (r ∘ some) v) (some x) none ≤ f) :
    ((reach (ghost G S hh) (Source.table (r ∘ some) v) (some y) none
      (Source.physical A)).toReal * level β s^2)^2 ≤ multiplier c d ξ H * (K*f)^2 *
      mean (ghost G S hh) r (some ∘ P) (box (3*s)) (some y) *
      chargeLoss (ghost G S hh) r (some ∘ P) β s t (tile t z) (some y) := by
  refine gain_hit _ r (some ∘ P) hβ hq ht (by omega) (by rw [tile_card]; exact (tile_size ht).1)
    hL hc hd hH hz (fun _ hi => mem_tile.mp hi) (tile_subset hs hz) hξ hu hn
    (erase_good G P S hh hr hm hl) ENNReal.toReal_nonneg ?_
  rw [erase_mean G P S hh hr]
  exact (hf h hh v hv hv' f hp hr' he).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
