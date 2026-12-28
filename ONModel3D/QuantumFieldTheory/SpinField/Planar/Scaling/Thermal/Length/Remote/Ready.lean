module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.PeakScale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Retain

/-! The two physical row estimates and the surviving mass of
remote labels, on exactly the same finite graph at the same
clock value. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Arrival (place)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response)
open Weak (level)
open Weak.Lower
open Current.Twist.Row.Jump (selected share selected_bound)

variable {I E : Type} [Fintype I] [Fintype E] {β ξ : ℝ} {i s t B L M N : ℕ}
    {z w : Site} {D : Finset Site}

structure Ready (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    (β : ℝ) (B s t : ℕ) (D : Finset Site) : Prop where
  size : (t:ℝ)^3 ≤ D.card
  inside : D ⊆ box (3*s)
  bound : 2 * ((bad G q P D s (portion B * X β s)).card:ℝ) * (s:ℝ)^2 ≤ D.card * (t:ℝ)^2
  upper : ∀ u ∈ box (3*s), ∀ v ∈ box (3*s),
    response G q (P u) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-u)

theorem Scale.radius (a : Scale L B M) (ht : 1 ≤ t) (hh : M*t ≤ s) :
    B ≤ s ∧ t ≤ s := by
  have hM : 0 < M := (by decide : 0 < 6).trans_le (a.six.trans a.room)
  exact ⟨(a.room.trans (Nat.le_mul_of_pos_right _ ht)).trans hh,
    (Nat.le_mul_of_pos_left _ hM).trans hh⟩

theorem Scale.inside (a : Scale L B M) (hh : M*t ≤ s)
    (hz : z ∈ box (2*s)) (hd : ∀ x ∈ D, x-z ∈ box (3*t)) :
    D ⊆ box (3*s) := by
  intro x hx
  rw [mem_box_norm]
  push_cast
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (a.interior hh hz (hd x hx))

theorem Ready.mass {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
    (h : Ready G q P β B (2^i) t D)
    (a : Scale L B M) (hb : β ∈ Set.Ioc 0 betaChi) (hi : Weak.Peak β i)
    (ht : 1 ≤ t) (hh : M*t ≤ 2^i)
    (hz : z ∈ box (2*2^i)) (hd : ∀ x ∈ D, x-z ∈ box (3*t))
    (hξ : 0 ≤ ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8) :
    share (portion B) β (2^i) * (box (3*2^i)).card * D.card ≤
      ∑ v ∈ selected G q P β ξ D (2^i) L t z, ∑ u ∈ D, response G q (P u) (P v) := by
  have hp := portion_pos (show 1 ≤ B from (by decide : 1 ≤ 6).trans a.six)
  have hs := (a.radius ht hh).2
  refine selected_bound G q P hb (ht.trans hs) hp.le hz hd hξ hu ?_
    (fun u h₁ => h.upper u (h.inside h₁)) (a.near hb hi ht hh)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (Nat.cast_pos.mpr (ht.trans hs) : (0:ℝ) < _))
  have hl := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_le.mpr hs) 2)
    (Nat.cast_nonneg (α := ℝ) D.card)
  linarith only [h.bound,hl]

theorem Scale.free (a : Scale L B M) (hb : β ∈ Set.Ioc 0 betaChi)
    (ht : 1 ≤ t) (hh : M*t ≤ s) (hz : z ∈ box (2*s))
    (hd : ∀ x ∈ D, x-z ∈ box (3*t)) (hD : (t:ℝ)^3 ≤ D.card)
    {q r : ↥(box N) → ℝ} (hq : Linear.Clear q w (4*s)) (hr : r ≤ q) :
    let G := freeGraph hb.1.le (box N)
    let P := place N w
    Weak.Loss.damage G q (box (3*s)) P r ≤ cutoff (portion B) β s t * ((box (3*s)).card:ℝ)^2 →
      Weak.Loss.damage G q D P r / (D.card:ℝ)^2 ≤ level β s ^ 2 ∧ Ready G r P β B s t D := by
  intro G P hl
  obtain ⟨hB,hs⟩ := a.radius ht hh
  obtain ⟨h₁,h₂⟩ := bounds hb a.six a.paid hB ht hs hD
    (fun x hx => a.interior hh hz (hd x hx)) hq hr hl
  exact ⟨h₁,hD,a.inside hh hz hd,h₂,clear hb hq (show 3*s ≤ 4*s by omega) hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
