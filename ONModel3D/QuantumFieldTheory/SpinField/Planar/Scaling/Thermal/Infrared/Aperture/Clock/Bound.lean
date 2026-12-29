module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Bound

/-! Bound the price of a hit in a protected box at the actual
temperature. The outer mass constraint is checked separately
on each radius before the free volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Length.Arrival
open Newton.Contact (Roots)
open Current.Twist.Row
open Current.Twist.Row.Aperture.Time (clear_small step_out place_inside)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Scaling.Record.Contact (clock)
open scoped ENNReal Classical

variable {β : Band} {N i j l L t R : ℕ} {a b : ↥(box N)} {z u : Site}
    {q : ↥(box N) → ℝ} {K C U k e c η F : ℝ}

local notation "ν" => XY.freeState β
local notation "G" => graph β N

open Current.Twist.Row.Aperture.Time (room disk_iff)
open Scaling.Record.Contact (around around_mem Hitting Rim disk embed)

def WeakHit (b : Band) (B : ℕ) (K : ℝ) (N i : ℕ) (z : Site) : Prop :=
  around z (B * 2^i) ⊆ box N → ∀ h : around z (10 * 2^i) ⊆ box N,
    Hitting (graph b N) (disk N z (B * (2:ℝ)^i))
      (fun a => a.val - z ∈ box (2^i)) (embed h)
      (ENNReal.ofReal (clock (XY.freeState b) i)) (ENNReal.ofReal K)

theorem pay_eq (h : around z t ⊆ box N) (hq : 0 ≤ q) (a b : ↥(box N)) :
    pay β N q z t a b / 2 =
      ∑ j : ↥(around z t), pairResponse G q a b (embed h j) / 2 := by
  unfold pay Label.diagonal
  rw [Finset.sum_div]
  let f (x : Site) (hx : x ∈ box t) : ↥(around z t) :=
    ⟨z+x,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  refine Finset.sum_bij f (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x _ y _ he
    exact add_left_cancel (congrArg Subtype.val he)
  · intro j _
    have hj : j.val-z ∈ box t := mem_box_norm.mpr (around_mem.mp j.property)
    exact ⟨j.val-z,hj,Subtype.ext (add_sub_cancel ..)⟩
  · intro x hx
    have he : place N z x = embed h (f x hx) :=
      Subtype.ext (place_eq (room h) x hx)
    rw [he,four,Sector.residual_pair _ hq]

theorem rim_out (a : ↥(box N)) (ha : Rim G (disk N z (11*(2:ℝ)^i)) a) :
    ¬cube z (10*2^i) a := by
  obtain ⟨_,w,hw,he⟩ := ha
  have hi : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  exact step_out (by omega) (show ¬cube z (11*2^i) w from mt (disk_iff w).mpr hw)
    ((norm_sub_rev _ _).trans (Linear.step_norm he))

theorem weakHit (hK : 0 < K) (hb : Budget β N i K) :
    ∀ z, WeakHit β 11 (2*K) N i z := by
  intro z hs h r hr hr' ht a b ha hb'
  have hc : Linear.Clear r z (11*2^i) :=
    ⟨hr,hr',room hs,fun x hx => ht x ((disk_iff x).mpr hx)⟩
  have hu := hb r z (clear_small hc (by omega)) a b (rim_out a ha) (rim_out b hb')
  have hp : clock ν i * hit β N r z (2^i) a b ≤
      2*K * (∑ j : ↥(around z (10*2^i)), pairResponse G r a b (embed h j) / 2) := by
    rw [← pay_eq h hr,mul_comm (clock ν i)]
    exact hu.trans_eq (by ring)
  have he := ENNReal.ofReal_le_ofReal hp
  rw [ENNReal.ofReal_mul (clock_pos β i).le,hit,
    ENNReal.ofReal_toReal (visit_finite _ hr),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2*K),
    ENNReal.ofReal_sum_of_nonneg
      (fun j _ => div_nonneg (pairResponse_nonneg G hr a b (embed h j)) zero_le_two)] at he
  exact he


def Bound (K : ℝ) : Prop :=
  ∀ b : Band, ∀ i : ℕ, (2:ℝ)^i * m b ≤ 1 →
    ∀ᶠ N in atTop, ∀ z, WeakHit b 11 K N i z

theorem bound {A : ℝ} (hl : 4 ≤ l) (hK : 0 ≤ K) (hr : Roots 1 K l)
    (hd : Density 1 c) (hc : 0 < c)
    (hg : Reheat.Growth η A C) (hA : 0 < A) (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∃ U > (0:ℝ), Bound U := by
  obtain ⟨_,_,_,hU,hs⟩ := squares hl hK hr hd hc hg hA hη hη'
  obtain ⟨U,hu,hh⟩ := chain hU hs
  exact ⟨2*U,by positivity,fun b i hi => (hh b i hi).mono fun _ h => weakHit hu h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock
end
