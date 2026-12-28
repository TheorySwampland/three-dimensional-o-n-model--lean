module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Protected ordinary dipoles at separated marks. The own partner
has an ordinary response in one dyadic interval. A second partner,
when present, is far enough to use the remote axial estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian
open Dipole.Label (Far)
open NearLeg.Label (far_ne)
open NonGaussian.Relative.Weak (State cross)
open NonGaussian.Threshold (axial)
open NonGaussian.Bridge (response fourPoint fourPoint_comm_right)
open Scaling.Thermal.Length.Return (Active)
open Scaling.Thermal.Length.Arrival (four)
open StatisticalMechanics.PhaseDiagram

structure Guard (ν : ProbabilityMeasure (SpinConfiguration 2))
    (m j s d l : ℕ) (b g ρ Z : ℝ) : Prop where
  width : 72 * 2^j ≤ s
  border : 120*s ≤ d
  gap : d+4*s ≤ l
  pos : 0 < g
  unit : 2 * axial ν (6*s) ≤ g
  remote : 2 * axial ν d ≤ threshold m * g
  axis : Axis.Estimate ν ρ (6*s) j Z
  cost : Z * NearLeg.width ν ρ j ≤ b

structure Partner (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset Site)
    (s : ℕ) (g : ℝ) (x a : Site) : Prop where
  inside : a ∈ D
  lower : Far s a x
  upper : dist a x ≤ ((2*s:ℕ):ℝ)
  small : g/4 ≤ twoPoint ν (x-a)
  large : twoPoint ν (x-a) ≤ g/2

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Finset Site}
    {m j s d l : ℕ} {g b ρ Z u : ℝ} {x y a e : Site}
    {X Y W N : List Site} {H : ℝ} {f : Site → Site}

namespace Guard

variable (h : Guard ν m j s d l b g ρ Z)
include h

theorem positive : 0 < s := lt_of_lt_of_le (by positivity) h.width

theorem spacing : 0 < l := by have := h.positive;have := h.gap;omega

theorem apart (hp : Partner ν D s g x a) (hq : Partner ν D s g y e) (he : Far l x y) :
    Far d a e :=
  cross hp.upper hq.upper (he.mono (by have := h.gap;omega))

theorem avoid (hp : Partner ν D s g y e) (he : Far l x y) : Far d x e :=
  cross (by rw [dist_self]; positivity) hp.upper (he.mono (by have := h.gap;omega))

theorem across (hs : (X++Y).Pairwise (Far l)) (hp : ∀ x ∈ X, Partner ν D s g x (f x))
    (hx : x ∈ X++Y) (ha : a ∈ X.map f) : Far s x a := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rcases eq_or_ne x z with rfl | he
  · exact (hp _ hz).lower.symm
  have : Std.Symm (Far l) := ⟨fun _ _ => Far.symm⟩
  exact (h.avoid (hp _ hz) (hs.set_pairwise hx (List.mem_append_left _ hz) he)).mono
    (by have := h.border;omega)

theorem spread (hs : (X++Y).Pairwise (Far l))
    (hp : ∀ x ∈ X, Partner ν D s g x (f x)) :
    (X++Y++X.map f).Pairwise (Far s) := by
  have hd := h.border
  have hl := h.gap
  refine List.pairwise_append.mpr ⟨hs.imp (fun he => he.mono (by omega)),?_,
    fun _ hx _ ha => h.across hs hp hx ha⟩
  apply List.pairwise_map.mpr
  exact (List.pairwise_append.mp hs).1.imp_of_mem fun {x y} hx hy he =>
    (h.apart (hp x hx) (hp y hy) he).mono (by omega)

theorem external (hp : ∀ x ∈ X, Partner ν D s g x (f x))
    (he : Outside ν u l (X++Y) W N H) :
    Outside ν u s (X++Y++X.map f) W N H := by
  rcases he with he|⟨a,e,ha,hd,ho,hh⟩
  · exact .inl he
  refine .inr ⟨a,e,ha,hd,?_,hh⟩
  intro z hz
  rcases List.mem_append.mp hz with hz|hz
  · have hl : s ≤ l := by have := h.gap;omega
    exact ⟨(ho _ hz).1.mono hl,(ho _ hz).2.mono hl⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  have hl : s ≤ d := by have := h.border;omega
  have hx' := List.mem_append_left Y hx
  exact ⟨(h.avoid (hp _ hx) (ho _ hx').1).mono hl,(h.avoid (hp _ hx) (ho _ hx').2).mono hl⟩

theorem distant (hν : Active ν) (ha : Far d x y) :
    2 * twoPoint ν (x-y) ≤ g := by
  refine le_trans ?_ h.unit
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply hν.magnetic_order.le_axis
  rw [← dist_eq_norm]
  exact ha.mono (by have := h.border;omega)

theorem axial_cost (hν : Active ν) (hb' : 0 ≤ b) (hs : Far s a x) (hd : Far d e x) :
    2 * fourPoint ν x x a e ≤ g*b := by
  have hw := h.width
  have hb := h.border
  have hi : (2:ℝ)^j ≤ ‖a-x‖ := by
    rw [← dist_eq_norm]
    have hx := hs.mono (by omega : 2^j ≤ s)
    rw [Far,Nat.cast_pow,Nat.cast_two] at hx
    exact hx
  have hj : 8*((6*s:ℕ):ℝ)+64*(2:ℝ)^j ≤ ‖e-x‖ := by
    rw [← dist_eq_norm]
    rw [Far] at hd
    push_cast
    have hw' : 72*(2:ℝ)^j ≤ s := by exact_mod_cast hw
    have hb' : 120*(s:ℝ) ≤ d := by exact_mod_cast hb
    linarith only [hd,hw',hb']
  have hz := h.axis _ _ hi hj
  rw [Scaling.Thermal.Length.Return.Label.center hν]
  refine (mul_le_mul_of_nonneg_left hz zero_le_two).trans ?_
  have hn := hν.axial_nonneg (6*s)
  calc
    _ = 2 * axial ν (6*s) * (Z * NearLeg.width ν ρ j) := by ring
    _ ≤ 2 * axial ν (6*s) * b := mul_le_mul_of_nonneg_left h.cost (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right h.unit hb'

end Guard

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
    {C C₀ R : ℝ}

theorem Guard.placement (h : Guard ν m j s d l b g ρ Z)
    (hν : Active ν) (hk : Bulk ν G q P D m)
    (hfree : Profile ν m (2^j) s b u C₀) (hb : 0 ≤ b) (hu : axial ν (2^j) ≤ u)
    (hC₀ : 0 ≤ C₀) (hR : 1 ≤ R) (hrate : u ≤ R*g) (hC : 2*C₀*R^2 ≤ C) (hp : 16^m ≤ C)
    (hH : 0 ≤ H) (he : Outside ν u l (X++Y) W N H)
    (hs : (X++Y).Pairwise (Far l)) (hm : X.length+Y.length ≤ m)
    (hxy : X.length = Y.length+1)
    (hi : ∀ z ∈ X++Y, z ∈ D) (hw : ∀ z ∈ W, z ∈ D) (hn : ∀ z ∈ N, z ∈ D)
    (hf : ∀ z ∈ X, Partner ν D s g z (f z)) :
    Placement G q P b g H C X Y (X.map f) W N := by
  have ht (x) (hx : x ∈ X) := List.mem_append_left Y hx
  have hX (x) (hx : x ∈ X) := hi x (ht x hx)
  have hU (a) (ha : a ∈ X.map f) : a ∈ D := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact (hf _ hx).inside
  have hfar (x) (hx : x ∈ X) (y) (hy : y ∈ X) (he : x ≠ y) : Far l x y := by
    have : Std.Symm (Far l) := ⟨fun _ _ => Far.symm⟩
    exact hs.set_pairwise (ht _ hx) (ht _ hy) he
  have hordinary (x) (hx : x ∈ X) (z) (hz : z ∈ X) :
      (State.ofGraph G q P).pair x (f z) ≤ g := by
    refine (hk.pair hν (hX _ hx) (hf _ hz).inside).trans ?_
    rcases eq_or_ne x z with rfl|hne
    · linarith only [(hf _ hz).large]
    exact h.distant hν (h.avoid (hf _ hz) (hfar _ hx _ hz hne))
  have hsp := h.spread hs hf
  refine hk.placement hν hfree (by positivity) h.width hb h.pos hu hC₀ hR hrate hC
    hH (h.external hf he) hsp hm hxy (List.length_map ..) hX
    (fun _ hz => hi _ (List.mem_append_right _ hz)) hU hw hn ?_ ?_ ?_
  · have hx : X.Nodup := (List.pairwise_append.mp hs).1.imp (fun hxy => far_ne h.spacing hxy)
    have hl : X.length ≤ m := by omega
    refine le_trans (discount_price (J := State.ofGraph G q P) (f := f) h.pos hx hl ?_
      hordinary ?_ ?_) (mul_le_mul_of_nonneg_right hp ((State.ofGraph G q P).nonneg _))
    · intro z hz
      rw [hk.pair_eq (hX _ hz) (hf _ hz).inside]
      exact le_trans (by linarith only [(hf _ hz).small])
        (hk.lower _ (hX _ hz) _ (hf _ hz).inside)
    · intro z hz w hw hne
      exact (hk.pair hν (hX _ hz) (hX _ hw)).trans
        (h.distant hν ((hfar _ hz _ hw hne).mono (by have := h.gap;omega)))
    intro z hz w hw hne
    refine (hk.pair hν (hf _ hz).inside (hf _ hw).inside).trans
      (le_trans ?_ h.remote)
    refine mul_le_mul_of_nonneg_left (hν.magnetic_order.le_axis ?_) zero_le_two
    rw [← dist_eq_norm]
    exact h.apart (hf _ hz) (hf _ hw) (hfar _ hz _ hw hne)
  · intro x hx a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hx with hx | hx
    · rw [← hk.pair_eq (hX _ hx) (hf _ hz).inside]
      exact hordinary _ hx _ hz
    rw [← hk.pair_eq (hw _ hx) (hf _ hz).inside]
    refine (hk.pair hν (hw _ hx) (hf _ hz).inside).trans (h.distant hν (h.avoid (hf _ hz) ?_))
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
  refine (hk.three (hX _ hx) (hU _ ha) (hU _ he')).trans ?_
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp he'
  rcases eq_or_ne w x with hwe | hne'
  · subst w
    have hzx : z ≠ x := fun he => hne (congrArg f he)
    rw [fourPoint_comm_right]
    exact h.axial_cost hν hb (hf _ hw').lower (h.avoid (hf _ hz) (hfar _ hx _ hz hzx.symm)).symm
  exact h.axial_cost hν hb
    (h.across hs hf (ht _ hx) (List.mem_map.mpr ⟨z,hz,rfl⟩)).symm
    (h.avoid (hf _ hw') (hfar _ hx _ hw' hne'.symm)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
