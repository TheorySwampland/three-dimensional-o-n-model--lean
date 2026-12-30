module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Fee.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Split the curved slit into two interiors and four small crossings.
Choose the aperture before taking the thermal mesh limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit

open Set MeasureTheory Filter StatisticalMechanics
open UniqueCFT.Entropy.Sweep
open Equator.Arm.Opening.Guard (spot Flat bare covered knot parts bare_far bounded mem_cube)
open Equator.Loop.Time.Lower.Slit (Curve Column prior prior_iff column_mono covered_room knot_room)
open Detect.Displacement.Report (Layer.cmi)
open Guard (information release widen successive)
open scoped Classical Topology

private theorem collect {β : Length.Band} {J Q : Finset Site} {c : ℝ} {T : Fin 4 → Finset Site}
    (hc : ∀ k, ∀ I, J ⊆ I → I ⊆ J ∪ Finset.univ.biUnion T → information β I (T k) Q ≤ c) :
    information β J (Finset.univ.biUnion T) Q ≤ 4*c := by
  have h (L : Finset (Fin 4)) : information β J (L.biUnion T) Q ≤ L.card*c := by
    induction L using Finset.induction_on with
    | empty => simp [information,Layer.cmi]
    | @insert k L hk ih =>
      rw [Finset.biUnion_insert,Finset.union_comm,successive,Finset.card_insert_of_notMem hk,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add ih (hc k _ Finset.subset_union_left (Finset.union_subset_union
        (Finset.Subset.refl _) (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _))))
  exact (h Finset.univ).trans_eq (by norm_num)

def Caps (rows : ℕ → Length.Band) (f : Curve)
    (U : Ultrafilter ℕ) (R : ℕ → ℝ) : Prop :=
  ∀ a s ε : ℝ, 0 < a → a ≤ 1/8 → 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧
    ∀ᶠ i in U, ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ e : ℝ, 0 < e → e ≤ w →
      ∀ J P Q : Finset Site, Flat J → Flat P → Flat Q →
        (∀ y ∈ Q, ‖y‖ ≤ 8 * R i) →
        (∀ x ∈ J, spot ω x ∈ prior f (R i) a e) →
        (∀ x ∈ P, spot ω x ∈ Column f w (R i)) →
        (∀ x : Site, x 0 = 0 → ∀ y ∈ P, ‖x-y‖ ≤ s*R i →
          spot ω x ∈ prior f (R i) a e → x ∈ J) →
        (∀ x ∈ P, ∀ y ∈ Q, s*R i ≤ ‖x-y‖) → information (rows i) J P Q ≤ ε

theorem caps {rows : ℕ → Length.Band} (hcorner : Guard.Corner)
    {f : Curve} {U : Ultrafilter ℕ} {R : ℕ → ℝ} (hR : Tendsto R U atTop)
    (hmass : Tendsto (fun i => R i * Thermal.m (rows i)) U (𝓝 0))
    (ht : Thin rows f U R) (hl : Complete f) : Caps rows f U R := by
  intro a s ε ha _ hs hε
  obtain ⟨m,d,hd,hm⟩ := hcorner (ε/8) (by positivity)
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
  have hm' : Tendsto (fun i => 5*κ * (R i * Thermal.m (rows i))) U (𝓝 0) := by
    simpa only [mul_zero] using hmass.const_mul (5*κ)
  refine ⟨w,hw,?_⟩
  filter_upwards [h₁,h₂.along hR hmass,hn.eventually hm,hR.eventually_ge_atTop 1,
    hm'.eventually_le_const hd,
    (hR.const_mul_atTop hκ).eventually_ge_atTop 1] with i g₁ g₂ g₃ hr₁ hd' hr'
  intro ω hω e _ hew J P Q hJ hP hQ hbox hj hp hn hq
  let r := R i
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  specialize g₃ (rows i) (by
    have h₁ : 1 ≤ κ*r := hr'
    have h₂ := (Nat.ceil_lt_add_one (show 0 ≤ 4*κ*r by positivity)).le
    refine (mul_le_mul_of_nonneg_right (show (⌈4*κ*r⌉₊:ℝ) ≤ 5*κ*r by linarith only [h₁,h₂])
      (m_nonneg (Length.in_band (rows i).property))).trans ?_
    rw [mul_assoc]
    exact hd')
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
  have hb : information (rows i) J B Q ≤ ε/8 := by
    have hh : ∀ x ∈ B, ∀ y ∈ Q ∪ J, κ/2*r ≤ ‖x - y‖ := fun x hx y hy => by
      rcases Finset.mem_union.mp hy with hy|hy
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hr.le) (hq x (hB hx) y hy)
        linarith only [ks,hκ]
      have h := prior_iff.mp (hj y hy)
      have hplain : spot ω y ∈ Equator.Arm.Opening.prior r a 0 :=
        Equator.Arm.Opening.Guard.prior_iff.mpr
          ⟨h.1,by simpa only [zero_mul] using abs_nonneg (spot ω y).re,h.2.2⟩
      exact bare_far hx hplain
    have hFlat : Flat (Q ∪ J) := fun x hx => (Finset.mem_union.mp hx).elim (hQ x) (hJ x)
    have hBound (x : Site) (hx : x ∈ Q ∪ J) : ‖x‖ ≤ 8*r := by
      rcases Finset.mem_union.mp hx with hx|hx
      · exact hbox x hx
      have h := bounded hω (hJ x hx) (prior_iff.mp (hj x hx)).1.le
      change 1 ≤ r at hr₁
      linarith only [h,hr₁]
    have h := release (A := ∅) (J := J) (P := B) (rows i) (Finset.subset_union_left : Q ⊆ Q ∪ J)
      (by simp) (Finset.disjoint_left.mpr fun x hx hy => by
        have h := hh x hx x hy
        rw [sub_self,norm_zero] at h
        exact hkr.not_ge h)
    rw [Finset.inter_empty] at h
    exact h.trans (g₁ ω hω B (Q ∪ J) (fun x hx => hP x (hB hx)) hFlat
      (fun x hx => column hw₁' (hB hx)) hBound hh)
  have hc : information (rows i) (J ∪ B) C Q ≤ ε/8 := by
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
      information (rows i) I (knot ω r a κ P k) Q ≤ ε/8 := by
    rcases (knot ω r a κ P k).eq_empty_or_nonempty with h|⟨o,ho⟩
    · rw [h]
      simp only [information,Layer.cmi,Finset.union_empty]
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
  have h₀ := widen (J := J) (rows i) (parts ω r a κ P) (Finset.Subset.refl Q) (hd.mono_left
    (Finset.union_subset (Finset.union_subset hB hC) (Finset.biUnion_subset.mpr fun k _ => hK k)))
  have h₃ := collect (Q := Q) hk
  rw [successive,successive] at h₀
  exact (h₀.trans (add_le_add (add_le_add hb hc) h₃)).trans (by linarith only [hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit
end
