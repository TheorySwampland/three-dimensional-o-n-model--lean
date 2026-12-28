module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the second-moment tests to a graph with a distant
identification. The ordinary responses and three-site word are
taken directly from that graph. Reflection is needed only for the
separated word after choosing the two terminals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian NonGaussian.Bridge Arm
open NonGaussian.Relative.Weak (State)
open NonGaussian.Dipole.Label (Far)
open NonGaussian.NearLeg.Label (far_ne)
open NonGaussian.Threshold (axial)
open NonGaussian.NearLeg (width)
open Scaling.Thermal.Length.Return (Active)
open Scaling.Thermal.Length.Arrival (four)
open StatisticalMechanics.PhaseDiagram XY
open Production (Mirrored Reflected)
open Jump (tile)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
    {ν : Scaling.Collision.State} {o x y a e : Site} {m j s d l t : ℕ}
    {g b ρ Z u K L C C₀ R H : ℝ} {f : Site → Site}
    {X Y W N U : List Site}

namespace Pinned

variable (hk : Mirrored ν G q P o t ρ K L)
include hk

theorem pair_eq (hx : x ∈ tile t o) (hy : y ∈ tile t o) :
    (State.ofGraph G q P).pair x y = response G q (P x) (P y) := by
  simp only [State.pair,State.ofGraph,response,hk.full x hx,hk.full y hy,Real.sqrt_one,
    one_mul,map_div,relabel_evaluation]

theorem pair (hx : x ∈ tile t o) (hy : y ∈ tile t o) :
    (State.ofGraph G q P).pair x y ≤ 2 * twoPoint ν (x-y) := by
  rw [pair_eq hk hx hy]
  exact hk.upper x hx y hy

theorem three (h : Guard ν m j s d l b g ρ Z) (hν : Active ν) (ht : s ≤ t)
    (hb : 0 ≤ b) (hw : K * width ν ρ j ≤ b)
    (hx : x ∈ tile t o) (ha : a ∈ tile t o) (he : e ∈ tile t o)
    (ha' : Far s a x) (he' : Far d e x) : four G (P x) (P x) (P a) (P e) q ≤ g*b := by
  have hr : (2:ℝ)^j ≤ dist x a := by
    have hf := ha'.symm.mono (by have := h.width;omega : 2^j ≤ s)
    simpa only [Far,Nat.cast_pow,Nat.cast_two] using hf
  have hl : 112*(s:ℝ) ≤ dist x e := by
    have hf := he'.symm.mono (by have := h.border;omega : 112*s ≤ d)
    simpa only [Far,Nat.cast_mul,Nat.cast_ofNat] using hf
  have hp := hν.axial_nonneg (6*s)
  refine (hk.three j s h.width ht x hx a ha e he hr hl).trans ?_
  rw [mul_comm _ (axial ν (6*s))]
  exact (mul_le_mul_of_nonneg_left hw hp).trans
    (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 2)).trans h.unit) hb)

theorem placement (hp : Reflected ν (State.ofGraph G q P) (tile t o) m s b u C₀)
    (hb : 0 ≤ b) (hg : 0 < g) (hu : 0 ≤ u)
    (hC₀ : 0 ≤ C₀) (hR : 1 ≤ R) (hrate : u ≤ R*g) (hC : C₀*R^2 ≤ C)
    (hH : 0 ≤ H) (he : Outside ν u s (X++Y++U) W N H)
    (hsep : (X++Y++U).Pairwise (Far s)) (hm : X.length+Y.length ≤ m)
    (hxy : X.length = Y.length+1) (hc : U.length = X.length)
    (hX : ∀ v ∈ X++Y, v ∈ tile t o) (hU : ∀ v ∈ U, v ∈ tile t o)
    (hW : ∀ v ∈ W, v ∈ tile t o) (hN : ∀ v ∈ N, v ∈ tile t o)
    (hl : g^X.length ≤ C * (State.ofGraph G q P).read (labels X / labels U))
    (h₁ : ∀ x ∈ X++W, ∀ a ∈ U, response G q (P x) (P a) ≤ g)
    (h₂ : ∀ x ∈ X, ∀ a d, Stock U [a,d] → four G (P x) (P x) (P a) (P d) q ≤ g*b) :
    Placement G q P b g H C X Y U W N := by
  refine ⟨le_trans (by positivity) hC,hH,?_,hc,hl,h₁,h₂,?_⟩
  · intro v hv
    apply hk.full
    simp only [List.mem_append] at hv
    rcases hv with (hv|hv)|hv
    · exact hX _ (List.mem_append_left _ hv)
    · exact hU _ hv
    exact hW _ hv
  intro A T J F M V hx hv hw hm'
  have hi := hp hsep he hm hxy hx hv hw hm' (by
    intro v hv
    rw [List.mem_append,List.mem_append,List.mem_append] at hv
    rcases hv with ((hv|hv)|hv)|hv
    · exact hX _ hv
    · exact hU _ hv
    · exact hW _ hv
    exact hN _ hv)
  have hh : 0 ≤ if M=[] then H else 1 := by split <;> first | exact hH | exact zero_le_one
  have hj : u^(1+V.length) ≤ R^2 * g^(1+V.length) := by
    have hv := hw.length_eq
    rw [List.length_append] at hv
    have := he.size.1
    refine (pow_le_pow_left₀ hu hrate _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) (by positivity)
  refine hi.trans ?_
  let L := if M=[] then H else 1
  calc
    _ ≤ C₀ * b^(T.length+Y.length) * (R^2*g^(1+V.length)) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity)) hh
    _ = C₀*R^2 * b^(T.length+Y.length) * g^(1+V.length) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)) hh

end Pinned

theorem Guard.pinned (h : Guard ν m j s d l b g ρ Z)
    (hν : Active ν) (hk : Mirrored ν G q P o t ρ K L)
    (htile : s ≤ t) (hprice : K * NearLeg.width ν ρ j ≤ b)
    (hfree : Reflected ν (State.ofGraph G q P) (tile t o) m s b u C₀)
    (hb : 0 ≤ b) (hu : axial ν (2^j) ≤ u)
    (hC₀ : 0 ≤ C₀) (hR : 1 ≤ R) (hrate : u ≤ R*g) (hC : C₀*R^2 ≤ C) (hp : 16^m ≤ C)
    (hH : 0 ≤ H) (he : Outside ν u l (X++Y) W N H)
    (hs : (X++Y).Pairwise (Far l)) (hm : X.length+Y.length ≤ m)
    (hxy : X.length = Y.length+1)
    (hi : ∀ z ∈ X++Y, z ∈ tile t o) (hw : ∀ z ∈ W, z ∈ tile t o) (hn : ∀ z ∈ N, z ∈ tile t o)
    (hf : ∀ z ∈ X, Partner ν (tile t o) s g z (f z)) :
    Placement G q P b g H C X Y (X.map f) W N := by
  have ht (x) (hx : x ∈ X) := List.mem_append_left Y hx
  have hX (x) (hx : x ∈ X) := hi x (ht x hx)
  have hU (a) (ha : a ∈ X.map f) : a ∈ tile t o := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact (hf _ hx).inside
  have hfar (x) (hx : x ∈ X) (y) (hy : y ∈ X) (he : x ≠ y) : Far l x y := by
    have : Std.Symm (Far l) := ⟨fun _ _ => Far.symm⟩
    exact hs.set_pairwise (ht _ hx) (ht _ hy) he
  have hordinary (x) (hx : x ∈ X) (z) (hz : z ∈ X) :
      (State.ofGraph G q P).pair x (f z) ≤ g := by
    refine (Pinned.pair hk (hX _ hx) (hf _ hz).inside).trans ?_
    rcases eq_or_ne x z with rfl|hne
    · linarith only [(hf _ hz).large]
    exact h.distant hν (h.avoid (hf _ hz) (hfar _ hx _ hz hne))
  have hsp := h.spread hs hf
  refine Pinned.placement hk hfree hb h.pos ((hν.axial_nonneg _).trans hu) hC₀ hR hrate hC
    hH (h.external hf he) hsp hm hxy (List.length_map ..) hi hU hw hn ?_ ?_ ?_
  · have hx : X.Nodup := (List.pairwise_append.mp hs).1.imp (fun hxy => far_ne h.spacing hxy)
    have hl : X.length ≤ m := by omega
    refine le_trans (discount_price (J := State.ofGraph G q P) (f := f) h.pos hx hl ?_
      hordinary ?_ ?_) (mul_le_mul_of_nonneg_right hp ((State.ofGraph G q P).nonneg _))
    · intro z hz
      rw [Pinned.pair_eq hk (hX _ hz) (hf _ hz).inside]
      exact le_trans (by linarith only [(hf _ hz).small])
        (hk.lower _ (hX _ hz) _ (hf _ hz).inside)
    · intro z hz w hw hne
      exact (Pinned.pair hk (hX _ hz) (hX _ hw)).trans
        (h.distant hν ((hfar _ hz _ hw hne).mono (by have := h.gap;omega)))
    intro z hz w hw hne
    refine (Pinned.pair hk (hf _ hz).inside (hf _ hw).inside).trans
      (le_trans ?_ h.remote)
    refine mul_le_mul_of_nonneg_left (hν.magnetic_order.le_axis ?_) zero_le_two
    rw [← dist_eq_norm]
    exact h.apart (hf _ hz) (hf _ hw) (hfar _ hz _ hw hne)
  · intro x hx a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hx with hx | hx
    · rw [← Pinned.pair_eq hk (hX _ hx) (hf _ hz).inside]
      exact hordinary _ hx _ hz
    rw [← Pinned.pair_eq hk (hw _ hx) (hf _ hz).inside]
    refine (Pinned.pair hk (hw _ hx) (hf _ hz).inside).trans (h.distant hν (h.avoid (hf _ hz) ?_))
    rcases he with ⟨rfl,_⟩|⟨a,d,rfl,_,he,_⟩
    · contradiction
    rw [List.mem_singleton.mp hx]
    exact (he _ (ht _ hz)).1
  intro x hx a e hstock
  have ha : a ∈ X.map f := hstock.mem List.mem_cons_self
  have he' : e ∈ X.map f := hstock.mem (List.mem_cons_of_mem _ List.mem_cons_self)
  have hne : a ≠ e := far_ne h.positive
    ((List.pairwise_cons.mp (hstock.spread (List.pairwise_append.mp hsp).2.1)).1 _
      List.mem_cons_self)
  have h₁ := hU _ ha
  have h₂ := hU _ he'
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp he'
  rcases eq_or_ne w x with hwe | hne'
  · subst w
    have hzx : z ≠ x := fun he => hne (congrArg f he)
    have flip : four G (P x) (P x) (P (f z)) (P (f x)) q =
        four G (P x) (P x) (P (f x)) (P (f z)) q := by
      rw [four,four]
      exact congrArg (Sector.residual G q _) (add_comm _ _)
    rw [flip]
    exact Pinned.three hk h hν htile hb hprice (hX _ hx) h₂ h₁ (hf _ hw').lower
      (h.avoid (hf _ hz) (hfar _ hx _ hz hzx.symm)).symm
  exact Pinned.three hk h hν htile hb hprice (hX _ hx) h₁ h₂
    (h.across hs hf (ht _ hx) (List.mem_map.mpr ⟨z,hz,rfl⟩)).symm
    (h.avoid (hf _ hw') (hfar _ hx _ hw' hne'.symm)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
