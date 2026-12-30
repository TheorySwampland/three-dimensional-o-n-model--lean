module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Prices
import Mathlib.Tactic.Linarith

/-! Four regions covering the transverse seam in a physical annulus.
Three lie in caps and the fourth lies strictly between the two
charged preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (fieldMeasure)
open Thermal.Exclusion.Wall.Separation.Patch (Valid Spin Reading Dominates)
open Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
open Stress.Fixed.Shell.Slide (Local lower upper ratioCost)
open scoped Topology Classical

variable {ι : Type} {l : Filter ι} {P : ι → Pair} {D : ι → Set Site}
    {N r n : ι → ℕ} {a b c d e : ι → ℤ} {x y : ι → Site} {B : ℝ} {q : ℕ}

open Thermal.Exclusion (sites mem_sites)
open Sample.Tilt (endSite cut Priced)
open Stress.Fixed.Shell.Slide (ratioCost_pos)

variable {E : ι → Finset Site} {t z s : ℝ}

local notation "m₀" => 32 + ratioCost * 2

def plus (k : Fin 3) (t : ℝ) (m : ℕ) : Finset Site :=
  (sites t m).filter fun z => cut (t/4) m ≤ z k

def minus (k : Fin 3) (t : ℝ) (m : ℕ) : Finset Site :=
  (sites t m).filter fun z => z k ≤ -cut (t/4) m

private theorem coordinate_le {k : Fin 3} {m : ℕ} {z : Site} (h : z ∈ sites t m) :
    z k ≤ cut (2*t) m := by
  have hz : ‖z k‖ ≤ 2*t*m := (norm_le_pi_norm z k).trans (mem_sites.mp h).2
  have hv : ((z k).natAbs : ℝ) ≤ 2*t*m := by simpa only [Int.norm_eq_abs,Nat.cast_natAbs,Int.cast_abs] using hz
  have hh := Nat.le_floor hv
  unfold cut
  omega

abbrev Face := Fin 3 × Bool

def panel (k : Face) (t : ℝ) (m : ℕ) : Finset Site :=
  if k.2 then plus k.1 t m else minus k.1 t m

def Regions (l : Filter ι) (N : ι → ℕ) (P : ι → Pair) (t : ℝ) : Prop :=
  ∀ k, Controlled l P (fun i => panel k t (N i))

theorem regions (h : Priced l N z P) (hn : Tendsto N l atTop)
    (ht : 0 < t) (hz : 40*t < z) : Regions l N P t := by
  obtain ⟨s,hs,hu,hm⟩ := choose_radius ht
  obtain ⟨B,hb,hp⟩ := h s hs hu
  obtain ⟨q,hq⟩ := room ht hs
  let r (i : ι) := ⌊s*N i⌋₊
  let v (i : ι) := endSite z (N i)
  let a (i : ι) := cut (t/4) (N i)
  let b (i : ι) := cut (2*t) (N i)
  have hr : Tendsto r l atTop := (tendsto_nat_floor_mul_atTop _ hs).comp hn
  have h₁ (i : ι) : v i 1 = 0 := by simp [v,endSite]
  have h₂ (i : ι) : v i 2 = cut z (N i) := Pi.single_eq_same ..
  have hpay : Paid l P r B (fun _ => 0) v := hp
  have hgap : ∀ᶠ i in l, (0:Site) 2 + 16*r i < v i 2 := by
    filter_upwards [hr.eventually_gt_atTop 0] with i hi
    obtain ⟨hh,hk,hj⟩ := margins ht hz hs hm (N i)
    rw [h₂,Pi.zero_apply]
    unfold r at hi ⊢
    omega
  have ha (i : ι) : 32*(r i:ℤ) ≤ a i := by
    exact le_trans (le_add_of_nonneg_right (Int.natCast_nonneg _)) (margins ht hz hs hm (N i)).1
  rintro ⟨k,_|_⟩
  · change Controlled l P (fun i => minus k t (N i))
    refine hpay.cap hb hr hgap (.of_forall fun i => ⟨k,-a i,.inr ⟨?_,?_,?_⟩⟩)
    · rw [Pi.zero_apply]; have := ha i; omega
    · have hz : 0 ≤ v i k := by
        by_cases hk : k = 2
        · rw [hk,h₂]
          exact Int.natCast_nonneg _
        simp [v,endSite,hk]
      have := ha i
      omega
    exact fun _ hi => (Finset.mem_filter.mp hi).2
  change Controlled l P (fun i => plus k t (N i))
  by_cases hk : k = 2
  case neg =>
    refine hpay.cap hb hr hgap (.of_forall fun i => ⟨k,a i,.inl ⟨?_,?_,?_⟩⟩)
    · rw [Pi.zero_apply,zero_add]; exact ha i
    · rw [show v i k = 0 by simp [v,endSite,hk],zero_add]; exact ha i
    exact fun _ hi => (Finset.mem_filter.mp hi).2
  subst k
  let f (i : ι) := b i + ((ratioCost * (2*r i) : ℕ):ℤ)
  refine hpay.slab (a := fun i => 32*r i) (b := a) (c := b) (d := b) (e := f) (q := q)
    hb hr hr ?_ ?_ ?_ ?_
  · refine .of_forall fun i => ⟨by rw [Pi.zero_apply,zero_add],?_⟩
    rw [h₂]
    exact (margins ht hz hs hm (N i)).2.2
  · refine .of_forall fun i =>
      ⟨(margins ht hz hs hm (N i)).1,(margins ht hz hs hm (N i)).2.1,le_rfl⟩
  · refine .of_forall fun i => ⟨Finset.finite_toSet _,fun z hz => ?_⟩
    obtain ⟨hz,hh⟩ := Finset.mem_filter.mp hz
    exact ⟨hh,coordinate_le hz⟩
  filter_upwards [hr.eventually_gt_atTop 0] with i hi
  rw [Pi.zero_apply,h₁,add_zero]
  exact ⟨fun _ hz => coordinate_le (Finset.mem_filter.mp hz).1,hq (N i) hi,hq (N i) hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
