module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Price

/-! Assign a common price to ordinary labels outside the separated
centers. This permits two independently close pairs, one in each copy,
while keeping the auxiliary dipoles and their lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection

open MeasureTheory NonGaussian
open NonGaussian.NearLeg.Label (Domain Choice Layout Estimate Small value pad rate zone far_ne price)
open NonGaussian.NearLeg.Mirror (tip tip_dist)
open NonGaussian.Dipole.Label (Far)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (axial)
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Scaling.Thermal.Length.Return.Label (magnetic local_upper rate_pos rate_sq)
open Scaling.Collision (State)
open Moment (leftWord)

structure Arrangement (C D : List Site) (r d : ℕ) : Prop where
  positive : 0 < r
  scale : r ≤ d
  spread : C.Pairwise (Far (d+2*r))
  far : ∀ x ∈ D, ∀ y ∈ C, Far (2*r) x y

section Chart

variable {ν : State} {r d m : ℕ} {B W δ : ℝ} {C D : List Site}

def fee (ν : State) (D : List Site) (r : ℕ) (W : ℝ) (z : Site) :=
  if z ∈ D then Real.sqrt W else rate ν r

theorem rate_le (hw : axial ν r ≤ W) (D : List Site) (z : Site) :
    rate ν r ≤ fee ν D r W z := by
  unfold fee
  split
  · exact Real.sqrt_le_sqrt hw
  exact le_rfl

namespace Arrangement

variable (h : Arrangement C D r d)

include h in
theorem separate {x y : Site} (hx : x ∈ C) (hy : y ∈ C) (he : x ≠ y) :
    Far (d+2*r) x y := by
  have : Std.Symm (Far (d+2*r)) := ⟨fun _ _ => Far.symm⟩
  exact h.spread.set_pairwise hx hy he

def domain (h : Arrangement C D r d) : Domain where
  centers := {x | x ∈ C}
  sites := {z | z ∈ D ∨ ∃ x ∈ C, zone r x z}
  zone := zone r
  self := fun _ _ => .inl rfl
  included := fun {_ _} hx hz => .inr ⟨_,hx,hz⟩
  unique := fun {_ _ _} hx hy hu hv => Classical.byContradiction fun he =>
    far_ne (h.positive.trans_le h.scale) (zone.cross hu hv (h.separate hx hy he)) rfl

theorem choice (t : Fin 3) : Choice h.domain (tip r t) :=
  fun x _ => ⟨.inr ⟨t,rfl⟩,far_ne h.positive (show Far r (tip r t x) x from (tip_dist ..).ge)⟩

include h in
theorem outside {x z : Site} (hx : x ∈ C) (hz : zone r x z) : z ∉ D :=
  fun he => far_ne h.positive (hz.boundary (h.far _ he _ hx)) rfl

theorem pair (hν : Active ν) (hw : axial ν r ≤ W)
    (hh : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → twoPoint ν (a-b) ≤ W)
    (x : Site) (hx : x ∈ h.domain.sites) (y : Site) (hy : y ∈ h.domain.sites)
    (hne : x ≠ y) : twoPoint ν (x-y) ≤ fee ν D r W x * fee ν D r W y := by
  have hp := rate_pos hν r
  have aux (hs : Far r x y) : twoPoint ν (x-y) ≤ fee ν D r W x * fee ν D r W y := by
    refine (magnetic hν hs).trans ?_
    rw [← rate_sq hν,sq]
    exact mul_le_mul (rate_le hw D x) (rate_le hw D y) hp.le (hp.le.trans (rate_le hw D x))
  rcases hx with hx|⟨a,ha,hx⟩ <;> rcases hy with hy|⟨b,hb,hy⟩
  · rw [fee,fee,ite_eq_left hx,ite_eq_left hy,← sq,Real.sq_sqrt ((hν.axial_nonneg _).trans hw)]
    exact hh x hx y hy hne
  · exact aux (hy.boundary (h.far x hx _ hb))
  · exact aux (hx.boundary (h.far y hy _ ha)).symm
  rcases eq_or_ne a b with rfl | he
  · exact aux (hx.separate hy hne)
  exact aux ((hx.cross hy (h.separate ha hb he)).mono h.scale)

open NearLeg.Label (single_eq pair_eq)

theorem single (hν : Active ν) (hb : amplitude ν (r/4) ≤ B)
    (hw : axial ν r ≤ W) (x : Site) (hx : x ∈ C) (t : Fin 3)
    (z : Site) (hz : z ∈ h.domain.sites) (hne : z ≠ x) :
    value ν [x] [] [] [z,tip r t x] ≤ 9 * B * fee ν D r W z * rate ν r := by
  have hu : Far r z x := by
    rcases hz with hd|⟨y,hy,he⟩
    · exact (h.far _ hd _ hx).mono (by omega)
    rcases eq_or_ne y x with rfl|hn
    · exact he.separate (.inl rfl) hne
    exact (he.cross (.inl rfl) (h.separate hy hx hn)).mono h.scale
  have hv : Far r (tip r t x) x := (tip_dist ..).ge
  have hB := (hν.amplitude_pos _).le.trans hb
  have hp := rate_pos hν r
  rw [single_eq]
  refine (local_upper hν hu hv).trans ((mul_le_mul_of_nonneg_right
    (show 8 * amplitude ν (r/4) ≤ 9 * B by linarith only [hb,hB]) (hν.axial_nonneg _)).trans ?_)
  rw [← rate_sq hν,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rate_le hw D z)
    (by positivity)) hp.le

include h in
theorem choose_direction (hν : Active ν)
    (hb : amplitude ν (r/4) ≤ B) (x : Site) (Y : List Site)
    (hn : (x::Y).Nodup) (hs : ∀ z ∈ x::Y, z ∈ C) :
    ∃ t : Fin 3, ∀ y, Y = [y] →
      value ν [x] [y] [tip r t y] [tip r t x] ≤ (9*B)^2 * rate ν r ^ 2 := by
  by_cases he : ∃ y, Y = [y]
  · obtain ⟨y,rfl⟩ := he
    have hf := h.separate (hs x (by simp)) (hs y (by simp)) (by simpa using hn)
    obtain ⟨t,ht⟩ := Return.Label.transverse hν (hf.mono (by omega : r ≤ d+2*r))
    refine ⟨t,fun z hz => ?_⟩
    obtain rfl := List.cons.inj hz |>.1
    rw [pair_eq,rate_sq hν]
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (hν.axial_nonneg _))
    have hp := hν.amplitude_pos (r/4)
    linarith only [pow_le_pow_left₀ hp.le hb 2,sq_nonneg B]
  exact ⟨0,fun y hy => (he ⟨y,hy⟩).elim⟩

theorem estimate (hν : Active ν) (hb : amplitude ν (r/4) ≤ B)
    (hw : axial ν r ≤ W) (hh : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → twoPoint ν (a-b) ≤ W)
    (hd : δ ≤ 1) (ha : axial ν d ≤ δ * axial ν r)
    (hl : ∀ {E f A}, Small ν E f A δ →
      ∀ x Y, (x::Y).Nodup → (∀ z ∈ x::Y, z ∈ E.centers) → Y.length ≤ m →
        A^(Y.length+1)/2 ≤ pad ν f x Y) :
    Estimate ν h.domain (fee ν D r W) (rate ν r) (9*B) m := by
  have hp := rate_pos hν r
  have hB := (hν.amplitude_pos _).le.trans hb
  refine ⟨hp,by positivity,fun z => hp.le.trans (rate_le hw D z),?_,h.pair hν hw hh,?_⟩
  · intro x hx z hz
    exact ite_eq_right (h.outside hx hz)
  intro x Y hn hs hm
  obtain ⟨t,ht⟩ := h.choose_direction hν hb x Y hn hs
  refine ⟨tip r t,h.choice t,?_,h.single hν hb hw _ (hs _ List.mem_cons_self) t,ht⟩
  rw [rate_sq hν]
  have he : Small ν h.domain (tip r t) (axial ν r) δ :=
    ⟨h.choice t,hν.axial_pos _,hd,fun x _ => Return.Label.tip_axial hν r t x,
      fun _ hx _ hy hn _ _ hu hv =>
        (magnetic hν (zone.cross hu hv (h.separate hx hy hn))).trans ha⟩
  exact hl he x Y hn hs (by omega)

end Arrangement

end Chart

variable {D X Y T P N : List Site} {r d : ℕ}

namespace Arrangement

theorem layout (h : Arrangement (X++Y++T) D r d)
    (hd : D.Nodup) (hp : (P++N).Perm (D++T)) :
    Layout h.domain X Y P N := by
  have hr := h.positive
  have hn := h.spread.imp (fun ht => far_ne (by omega : 0 < d+2*r) ht)
  have hm : ∀ z ∈ P++N, ∀ x ∈ X++Y, ¬ zone r x z := by
    intro z hz x hx ht
    have hf : Far (2*r) z x := by
      rcases List.mem_append.mp (hp.mem_iff.mp hz) with hD|hT
      · exact h.far _ hD _ (List.mem_append_left _ hx)
      exact ((List.pairwise_append.mp h.spread).2.2 _ hx _ hT).symm.mono (by omega)
    exact far_ne hr (ht.boundary hf) rfl
  have hu (z) (hz : z ∈ P++N) : z ∈ h.domain.sites := by
    rcases List.mem_append.mp (hp.mem_iff.mp hz) with hD|hT
    · exact .inl hD
    exact .inr ⟨z,List.mem_append_right _ hT,.inl rfl⟩
  have ht (x) (hx : x ∈ X++Y) : x ∈ h.domain.centers := List.mem_append_left _ hx
  have hn' : (P++N).Nodup := by
    refine hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hd,(List.nodup_append.mp hn).2.1,?_⟩)
    intro x hx y hx' he
    subst y
    exact far_ne (by omega : 0 < 2*r) (h.far x hx x (List.mem_append_right _ hx')) rfl
  refine ⟨(List.nodup_append.mp hn).1,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact fun _ hx => ht _ (List.mem_append_left _ hx)
  · exact fun _ hx _ hz => hm _ (List.mem_append_left _ hz) _ (List.mem_append_left _ hx)
  · exact fun _ hx hz => hm _ (List.mem_append_right _ hz) _ (List.mem_append_left _ hx) (.inl rfl)
  · exact fun _ hx => ht _ (List.mem_append_right _ hx)
  · exact fun _ hx _ hz => hm _ (List.mem_append_right _ hz) _ (List.mem_append_right _ hx)
  · exact fun _ hx hz => hm _ (List.mem_append_left _ hz) _ (List.mem_append_right _ hx) (.inl rfl)
  · exact fun _ hz => hu _ (List.mem_append_left _ hz)
  · exact fun _ hz => hu _ (List.mem_append_right _ hz)
  exact fun _ hz hnz => (List.nodup_append.mp hn').2.2 _ hz _ hnz rfl

theorem total (h : Arrangement (X++Y++T) D r d) (ν : State) (W : ℝ)
    (hp : (P++N).Perm (D++T)) :
    price (fee ν D r W) P * price (fee ν D r W) N =
      (Real.sqrt W)^D.length * (rate ν r)^T.length := by
  have he : D.map (fee ν D r W) = D.map (fun _ => Real.sqrt W) :=
    List.map_congr_left fun _ hx => ite_eq_left hx
  have hf : T.map (fee ν D r W) = T.map (fun _ => rate ν r) := by
    apply List.map_congr_left
    intro x hx
    exact ite_eq_right (h.outside (List.mem_append_right _ hx) (.inl rfl))
  have hh := (hp.map (fee ν D r W)).prod_eq
  rw [List.map_append,List.map_append,List.prod_append,List.prod_append,he,hf,
    List.map_const',List.map_const',List.prod_replicate,List.prod_replicate] at hh
  exact hh

end Arrangement

theorem uniform (m n : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ C ≥ (1:ℝ), ∀ {ν : State}, Active ν →
      ∀ {r s : ℕ} {B W : ℝ}, 0 < r → (k+2)*r ≤ s →
      amplitude ν (r/4) ≤ B → axial ν r ≤ W → ∀ X Y P N T D : List Site,
      X.length + Y.length ≤ m → P.length + N.length ≤ n →
      2*X.length + P.length = 2*Y.length + N.length →
      (X++Y++T).Pairwise (Far s) → D.Nodup → (P++N).Perm (D++T) →
      (∀ a ∈ D, ∀ x ∈ X++Y++T, Far (2*r) a x) →
      (∀ a ∈ D, ∀ b ∈ D, a ≠ b → twoPoint ν (a-b) ≤ W) →
      Dipole.corr ν (leftWord X Y P N) ≤ C * ((9*B)^(X.length+Y.length) *
        ((Real.sqrt W)^D.length * (rate ν r)^T.length)) := by
  obtain ⟨C,hC,hlevel⟩ := Return.Label.uniform m n
  obtain ⟨δ,hδ,hδ',hsmall⟩ := Return.Label.pad_lower m
  obtain ⟨k,hk,hd⟩ := Ratio.Window.drop (inv_pos.mpr hδ)
  refine ⟨k,hk,C,hC,?_⟩
  intro ν hν r s B W hr hs hb hw X Y P N T D hm hn hbal ho hD hp ha hh
  have he : Arrangement (X++Y++T) D r (k*r) :=
    ⟨hr,Nat.le_mul_of_pos_left _ hk,ho.imp (fun h => h.mono (by rwa [← Nat.add_mul])),ha⟩
  have hδ₀ := (inv_mul_le_iff₀ hδ).mp (hd hν _ hr)
  have he' := he.estimate hν hb hw hh hδ' hδ₀ (hsmall hν)
  have hbound := hlevel hν he' le_rfl X Y P N hm hn (he.layout hD hp) hbal
  unfold NearLeg.Label.Bound NearLeg.Label.cost at hbound
  rw [mul_assoc ((9*B)^(X.length+Y.length)),he.total ν W hp] at hbound
  exact hbound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection
end
