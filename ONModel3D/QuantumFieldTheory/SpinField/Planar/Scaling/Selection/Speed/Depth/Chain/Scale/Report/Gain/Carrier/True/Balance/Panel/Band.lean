module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Across
import Mathlib.Tactic.Positivity

/-! Uniform separation for all sufficiently distant annuli, with conversions at the requested moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}
variable [Fintype X] {p : Law (Word X N)} {b : Site → X → A}
    {ε ρ : ℝ} {F G : Word X N → ℝ}

def BarrierBand (P : Precision) (p : Law (Word X N)) (b : Site → X → A) (k s : ℕ) : Prop :=
  ∀ {m n : ℕ}, s ≤ n → 2*m+32 ≤ n → ∀ h : box n ⊆ box N, Barrier p b m h (P.E^k)

theorem BarrierBand.get (hs : BarrierBand P p b i s) (hk : k ≤ i) (ha : s ≤ n)
    (hm : 2*m+32 ≤ n) (h : box n ⊆ box N) : Barrier p b m h (P.E^k) := by
  intro F hf hF
  obtain ⟨g,hg,h₁⟩ := hs ha hm h F hf hF
  exact ⟨g,hg,fun G hG he => (h₁ G hG he).trans (pow_le_pow_of_le_one P.positive.le P.small hk)⟩

theorem BarrierBand.separate (hs : BarrierBand P p b i s)
    (hk : 0 < k) (hi : k ≤ i) (hn : s ≤ n) (hm : 2*m+32 ≤ n) (hl : n ≤ N) :
    Across p (chart b) k P.E (fun j => j.val ∈ box m) (fun j => j.val ∉ domain n) :=
  (hs.get hi hn hm (box_subset hl)).across hk P.positive.le le_rfl

theorem BarrierBand.of_exp {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hd : C*Real.exp (-(c*s)) ≤ P.E^k)
    (hs : ∀ {m n : ℕ} (h : box n ⊆ box N), 2*m+32 ≤ n →
      Barrier p b m h (C*Real.exp (-(c*n)))) :
    BarrierBand P p b k s := by
  intro m n hn hm h F hf hF
  obtain ⟨g,hg,h₁⟩ := hs h hm F hf hF
  refine ⟨g,hg,fun G hG he => (h₁ G hG he).trans (le_trans ?_ hd)⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hc.le))) hC

omit [Fintype X] in
theorem Outside.edge (h : Outside m F) (hn : n ≤ m) :
    ReadsOn (fun i : ↥(box N) => i.val ∉ domain n) F :=
  fun x y e => h x y fun i hi => e i fun hh => hi (box_subset ((Nat.sub_le n 4).trans hn) hh)

omit [Fintype X] in
theorem Outside.lower (h : Outside m F) (hn : n ≤ m) : Outside n F :=
  fun x y e => h x y fun i hi => e i fun hh => hi (box_subset hn hh)

omit [Fintype X] in
theorem Outside.add (h : Outside m F) (h' : Outside m G) : Outside m (F+G) :=
  fun x y e => congrArg₂ (· + ·) (h x y e) (h' x y e)

omit [Fintype X] in
theorem Outside.crop (h : Outside m F) (hw : StatisticalMechanics.move z (box N) ⊆ box l)
    (hz : z ∈ box a) (ha : a+n ≤ m) : Outside n (F ∘ Balance.crop hw) := by
  intro x y e
  refine h _ _ fun j hj => e (atSite hw j) fun hi => hj ?_
  have hv : z+j.val ∈ box n := hi
  simpa only [neg_add_cancel_left] using add_inside (neg_inside hz) hv ha

omit [Fintype X] in
theorem reads_crop (h : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F)
    (hw : StatisticalMechanics.move z (box N) ⊆ box l)
    (hz : z ∈ box a) (ha : a+m ≤ n) :
    ReadsOn (fun i : ↥(box l) => i.val ∈ box n) (F ∘ crop hw) :=
  fun _ _ e => h _ _ fun j hj => e (atSite hw j) (add_inside hz hj ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
