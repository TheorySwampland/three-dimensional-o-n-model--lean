module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The complete record inside the caps and the unmeasured column
outside combine with the four crossing estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (spot Flat bare covered knot parts bare_far collect corner bounded mem_cube
  release widen successive)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

theorem prior_iff {f : Curve} {r a e : ℝ} {z : ℂ} : z ∈ prior f r a e ↔
    ‖z‖ < r ∧ e*r ≤ |z.re-f.line r z.im| ∧ r-a*r < |z.im| := by
  change (z ∈ Arm.Slot.D r ∧ e*r ≤ |z.re-f.line r z.im|) ∧
    z ∈ Arm.Slot.D r ∧ r-a*r < |z.im| ↔ _
  rw [Arm.Opening.disk]
  tauto

def Caps (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Curve)
    (U : Ultrafilter ℕ) (R : ℕ → ℝ) : Prop :=
  ∀ a s ε : ℝ, 0 < a → a ≤ 1/8 → 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧
    ∀ᶠ i in U, ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ e : ℝ, 0 < e → e ≤ w →
      ∀ J P Q : Finset Site, Flat J → Flat P → Flat Q →
        (∀ y ∈ Q, ‖y‖ ≤ 8 * R i) →
        (∀ x ∈ J, spot ω x ∈ prior f (R i) a e) →
        (∀ x ∈ P, spot ω x ∈ Column f w (R i)) →
        (∀ x : Site, x 0 = 0 → ∀ y ∈ P, ‖x-y‖ ≤ s*R i →
          spot ω x ∈ prior f (R i) a e → x ∈ J) →
        (∀ x ∈ P, ∀ y ∈ Q, s*R i ≤ ‖x-y‖) → Layer.cmi ν J P Q ≤ ε

theorem caps {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {f : Curve} {U : Ultrafilter ℕ} {R : ℕ → ℝ} (hR : Tendsto R U atTop)
    (ht : Thin ν f U R) (hl : Complete ν f) : Caps ν f U R := by
  intro a s ε ha _ hs hε
  obtain ⟨m,hm⟩ := corner hν (ε/8) (by positivity)
  let κ := min (a/4) (min s (s/(5*((m:ℝ)+1))))
  have hκ : 0 < κ := by unfold κ; positivity
  have ks : κ ≤ s := (min_le_right ..).trans (min_le_left ..)
  have km : κ*(5*((m:ℝ)+1)) ≤ s :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨w₁,hw₁,h₁⟩ := ht (κ/2) (ε/8) (by positivity) (by positivity)
  obtain ⟨w₂,hw₂,h₂⟩ := hl (κ/8) (ε/8) (by positivity) (by positivity)
  let w := min (κ/8) (min w₁ w₂)
  have hw : 0 < w := by unfold w; positivity
  have hwκ : w ≤ κ/8 := min_le_left ..
  have hw₁' : w ≤ w₁ := (min_le_right ..).trans (min_le_left ..)
  have hw₂' : w ≤ w₂ := (min_le_right ..).trans (min_le_right ..)
  have hn : Tendsto (fun i => ⌈4*κ*R i⌉₊) U atTop :=
    tendsto_nat_ceil_atTop.comp (hR.const_mul_atTop (by positivity))
  refine ⟨w,hw,?_⟩
  filter_upwards [h₁,hR.eventually h₂,hn.eventually hm,hR.eventually_ge_atTop 1,
    (hR.const_mul_atTop hκ).eventually_ge_atTop 1] with i g₁ g₂ g₃ hr₁ hr'
  intro ω hω e _ hew J P Q hJ hP hQ hbox hj hp hn hq
  let r := R i
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have column {v : ℝ} (hv : w ≤ v) {x : Site} (hx : x ∈ P) : spot ω x ∈ Column f v r :=
    column_mono f hr.le hv (hp x hx)
  have hsr : 0 < s*r := by positivity
  have hkr : 0 < κ/2*r := by positivity
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun x hx hy => by
    have h := hq x hx x hy
    rw [sub_self,norm_zero] at h
    exact hsr.not_ge h
  let B := bare ω r a κ P
  let C := covered ω r a κ P
  have hB : B ⊆ P := Finset.filter_subset _ _
  have hC : C ⊆ P := Finset.filter_subset _ _
  have hK (k) : knot ω r a κ P k ⊆ P := Finset.filter_subset _ _
  have hb : Layer.cmi ν J B Q ≤ ε/8 := by
    have hh : ∀ x ∈ B, ∀ y ∈ Q ∪ J, κ/2*r ≤ ‖x - y‖ := fun x hx y hy => by
      rcases Finset.mem_union.mp hy with hy|hy
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hr.le) (hq x (hB hx) y hy)
        linarith only [ks,hκ]
      have h := prior_iff.mp (hj y hy)
      have hplain : spot ω y ∈ Arm.Opening.prior r a 0 :=
        Arm.Opening.Guard.prior_iff.mpr
          ⟨h.1,by simpa only [zero_mul] using abs_nonneg (spot ω y).re,h.2.2⟩
      exact bare_far hx hplain
    have hFlat : Flat (Q ∪ J) := fun x hx => (Finset.mem_union.mp hx).elim (hQ x) (hJ x)
    have hBound (x : Site) (hx : x ∈ Q ∪ J) : ‖x‖ ≤ 8*r := by
      rcases Finset.mem_union.mp hx with hx|hx
      · exact hbox x hx
      have h := bounded hω (hJ x hx) (prior_iff.mp (hj x hx)).1.le
      change 1 ≤ r at hr₁
      linarith only [h,hr₁]
    have h := release (A := ∅) (J := J) (P := B) hν (Finset.subset_union_left : Q ⊆ Q ∪ J)
      (by simp) (Finset.disjoint_left.mpr fun x hx hy => by
        have h := hh x hx x hy
        rw [sub_self,norm_zero] at h
        exact hkr.not_ge h)
    rw [Finset.inter_empty] at h
    exact h.trans (g₁ ω hω B (Q ∪ J) (fun x hx => hP x (hB hx)) hFlat
      (fun x hx => column hw₁' (hB hx)) hBound hh)
  have hc : Layer.cmi ν (J ∪ B) C Q ≤ ε/8 := by
    refine g₂ ω hω (J ∪ B) C Q ?_ (fun x hx => hP x (hC hx))
      (fun x hx => column hw₂' (hC hx)) (fun x h₀ y hy hxy => ?_) fun x hx y hy => ?_
    · intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact hJ x hx
      exact hP x (hB hx)
    · obtain ⟨hnorm,hnear,hheight⟩ := covered_room hr hκ hwκ hp hy hxy
      by_cases h : e*r ≤ |(spot ω x).re-f.line r (spot ω x).im|
      · refine Or.inl (Finset.mem_union_left _ (hn x h₀ y (hC hy) (hxy.trans ?_)
          (prior_iff.mpr ⟨hnorm,h,hnear⟩)))
        exact mul_le_mul_of_nonneg_right (by linarith only [ks,hκ]) hr.le
      exact Or.inr ⟨(not_le.mp h).le.trans
        (mul_le_mul_of_nonneg_right (hew.trans hw₂') hr.le),hheight⟩
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hr.le) (hq x (hC hx) y hy)
    linarith only [ks,hκ]
  have hk (k) (I : Finset Site) (h₀ : J ∪ (B ∪ C) ⊆ I)
      (hi : I ⊆ J ∪ (B ∪ C) ∪ Finset.univ.biUnion (knot ω r a κ P)) :
      Layer.cmi ν I (knot ω r a κ P k) Q ≤ ε/8 := by
    rcases (knot ω r a κ P k).eq_empty_or_nonempty with h|⟨o,ho⟩
    · rw [h]
      simp only [Layer.cmi,Finset.union_empty]
      linarith only [hε]
    refine g₃ o I _ Q ?_ (fun x hx => mem_cube.mpr ?_)
      (Finset.disjoint_left.mpr fun y hy hz => ?_)
    · intro x hx
      rcases Finset.mem_union.mp (hi hx) with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · exact hJ x hx
        exact hP x ((Finset.union_subset hB hC) hx)
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
      exact hP x (hK j hj)
    · exact (knot_room hr (hwκ.trans (by linarith only [hκ])) hp hP hx ho).trans (Nat.le_ceil _)
    have h₁ := hq o (hK k ho) y hy
    have h₂ := mem_cube.mp hz
    rw [norm_sub_rev] at h₂
    have h₃ := (Nat.ceil_lt_add_one (show 0 ≤ 4*κ*r by positivity)).le
    rw [Nat.cast_mul] at h₂
    have hr'' : 1 ≤ κ*r := hr'
    have h₄ : (m:ℝ)*⌈4*κ*r⌉₊ ≤ m*(5*κ*r) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₃,hr'']) (Nat.cast_nonneg _)
    have h₅ := mul_le_mul_of_nonneg_right km hr.le
    have h₆ : 0 < κ*r := by positivity
    linarith only [h₁,h₂,h₄,h₅,h₆]
  have h₀ := widen (J := J) hν (parts ω r a κ P) (Finset.Subset.refl Q) (hd.mono_left
    (Finset.union_subset (Finset.union_subset hB hC) (Finset.biUnion_subset.mpr fun k _ => hK k)))
  have h₃ := collect (Q := Q) hk
  rw [successive,successive] at h₀
  exact (h₀.trans (add_le_add (add_le_add hb hc) h₃)).trans (by linarith only [hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
