module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Catalog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The preimages of the concentric circles form three pencils.
Their radius parameters stay separated by at least half the
original spacing. Pencils with different axes stay apart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Metric Set
open Refined.Section (Axis)
open Refined.Cell (envelope)
open Refined.Dyadic (Spaced)
open scoped Classical

abbrev Pencil := ℂ → ℝ → ℂ × ℝ

structure Ruler (V : Set ℂ) (φ : ℂ → ℂ) (F : Pencil) : Prop extends Coordinate V φ where
  preimage : ∀ c, Axis c → ∀ r ∈ Ioc (0:ℝ) 12,
    V ∩ (φ ⁻¹' ball c r) = V ∩ ball (F c r).1 (F c r).2
  bound : ∀ c, Axis c → ∀ r ∈ Ioc (0:ℝ) 12, ‖(F c r).1‖ ≤ 24 ∧ (F c r).2 ≤ 24
  radius : ∀ c, Axis c → ∀ r ∈ Ioc (0:ℝ) 12, r ≤ 2*(F c r).2
  separate : ∀ c, Axis c → ∀ d, Axis d → c ≠ d → ∀ r ∈ Ioc (0:ℝ) 12, ∀ t ∈ Ioc (0:ℝ) 12,
    1 ≤ dist (F c r) (F d t)
  spread : ∀ c, Axis c → ∀ r ∈ Ioc (0:ℝ) 12, ∀ t ∈ Ioc (0:ℝ) 12,
    |r-t| ≤ 2*dist (F c r) (F c t)

variable {V : Set ℂ} {φ : ℂ → ℂ} {F : Pencil} {s a b R u : ℝ} {K : Finset (ℂ × ℝ)}
    {i j : ℂ × ℝ}

def straight : Pencil := fun c r => (c,r)

theorem straight_rule (hu : u ∈ Ioo (1:ℝ) 2) : Ruler (envelope u) id straight := by
  refine ⟨native hu,fun _ _ _ _ => rfl,fun c hc _ hr => ⟨(Section.axis_norm hc).trans
    (by norm_num),hr.2.trans (by norm_num)⟩,fun _ _ r hr => ?_,?_,?_⟩
  · change r ≤ 2*r
    linarith only [hr.1]
  · intro c hc d hd he r hr t ht
    rw [Prod.dist_eq]
    exact le_max_of_le_left (Dyadic.axis_separated hc hd he)
  intro c _ r _ t _
  rw [Prod.dist_eq]
  exact (show |r-t| ≤ dist r t from by rw [Real.dist_eq]).trans
    ((le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

def drawnAt (F : Pencil) (a : ℝ) : Set (ℂ × ℝ) :=
  {i | ∃ c, Axis c ∧ ∃ k : ℕ, 0 < k ∧ (k:ℝ)*a ∈ Ioc (0:ℝ) 12 ∧ i = F c (k*a)}

def source (K : Finset (ℂ × ℝ)) (a : ℝ) := (K : Set (ℂ × ℝ)) ∪ drawnAt straight a

theorem source_catalog (hs : 0 < s) (ha : s ≤ a) (hu : a ≤ 1)
    (hk : Spaced K a) (hR : 12 ≤ R) (hr : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R) :
    Catalog s R (source K a) := by
  have hh : s^4 ≤ a^4 := pow_le_pow_left₀ hs.le ha _
  have hd {i} (hi : i ∈ drawnAt straight a) : Section.Allowed (2*a) a i := by
    obtain ⟨c,hc,k,_,hv,rfl⟩ := hi
    exact ⟨hc,hv.1,k,.inr rfl⟩
  have he {i} (hi : i ∈ source K a) : i ∈ K ∨ Section.Allowed (2*a) a i := hi.imp_right hd
  constructor
  · rintro i (hi|⟨c,hc,k,_,hv,rfl⟩)
    · exact hr _ hi
    exact ⟨(Section.axis_norm hc).trans (by linarith only [hR]),hv.2.trans hR⟩
  · rintro i (hi|hi)
    · exact hh.trans (hk.1 i hi)
    exact hh.trans ((Dyadic.fourth_le (hs.trans_le ha) hu).trans (Dyadic.radius (hs.trans_le ha) (hd hi)))
  exact fun _ hi _ hj hn => hh.trans (hk.union (hs.trans_le ha) hu (he hi) (he hj) hn)

theorem Ruler.catalog (g : Ruler V φ F) (hs : 0 < s) (hu : s ≤ 1/2) (hb : s ≤ b)
    (hr : 24 ≤ R) : Catalog s R (drawnAt F b) := by
  have hh : 2*s^4 ≤ s := by
    have h := pow_le_pow_of_le_one hs.le (by linarith only [hu] : s ≤ 1) (by decide : 2 ≤ 4)
    linarith only [h,mul_le_mul_of_nonneg_right hu hs.le]
  constructor
  · rintro _ ⟨c,hc,k,hk,hv,rfl⟩
    obtain ⟨h₁,h₂⟩ := g.bound c hc _ hv
    exact ⟨h₁.trans hr,h₂.trans hr⟩
  · rintro _ ⟨c,hc,k,hk,hv,rfl⟩
    have he : b ≤ (k:ℝ)*b := le_mul_of_one_le_left (hs.le.trans hb)
      (by exact_mod_cast (show 1 ≤ k from hk))
    linarith only [hh,hb,he,g.radius c hc _ hv]
  rintro _ ⟨c,hc,k,hk,hv,rfl⟩ _ ⟨d,hd,l,hl,hw,rfl⟩ hn
  by_cases he : c = d
  · subst d
    have ht : k ≠ l := fun h => hn (by rw [h])
    have hm := g.spread c hc _ hv _ hw
    rcases ht.lt_or_gt with h|h
    · have hi : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l from h)
      linarith only [hh,hb,hm,mul_le_mul_of_nonneg_right hi (hs.le.trans hb),
        neg_le_abs ((k:ℝ)*b - l*b)]
    have hi : (l:ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k from h)
    linarith only [hh,hb,hm,mul_le_mul_of_nonneg_right hi (hs.le.trans hb),
      le_abs_self ((k:ℝ)*b - l*b)]
  linarith only [hh,hu,g.separate c hc d hd he _ hv _ hw]

theorem Catalog.joined {L P : Set (ℂ × ℝ)} (g : Catalog s R L) (k : Catalog s R P)
    (h : ∀ i ∈ L, ∀ j ∈ P, s^4 ≤ dist i j) : Catalog s R (L ∪ P) := by
  refine ⟨fun i hi => hi.elim (g.room _) (k.room _),fun i hi => hi.elim (g.radius _) (k.radius _),?_⟩
  rintro i (hi|hi) j (hj|hj) hn
  · exact g.gap i hi j hj hn
  · exact h _ hi _ hj
  · rw [dist_comm]; exact h _ hj _ hi
  exact k.gap i hi j hj hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
