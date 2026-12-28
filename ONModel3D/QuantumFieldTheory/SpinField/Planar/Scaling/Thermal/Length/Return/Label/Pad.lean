module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Pad
import Mathlib.Tactic.Abel

/-! Uniform lower bound for auxiliary dipoles. Separate the new
dipole from the terms where its leg crosses into the old list.
The latter are bounded by a factorial times the crossed pair cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label

open NonGaussian Dipole Bridge.Arm
open Dipole.Label (leg_cut cut_cons cut_bound label_remove atSites)
open NearLeg.Label (Domain Small price previous pad)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Collision (State)

variable {ν : State} {D : Domain} {x a b : Site}
    {f : Site → Site} {A δ ε : ℝ} {M : ℕ} {Y : List Site}

private theorem plain (hν : Active ν) (ha : 0 < A) {P N : List Site} (hl : P.length = N.length)
    (hp : ∀ x ∈ P, ∀ y ∈ N, twoPoint ν (x-y) ≤ A) :
    corr ν (labels P / labels N) ≤ N.length.factorial * A ^ N.length := by
  have h := ordinary hν (w := fun _ => Real.sqrt A) P N hl (fun x hx y hy => by
    rw [← sq, Real.sq_sqrt ha.le]
    exact hp x hx y hy)
  simp only [price, List.map_const', List.prod_replicate, hl] at h
  rw [mul_assoc, ← sq, ← pow_mul, mul_comm N.length, pow_mul, Real.sq_sqrt ha.le] at h
  exact h

local macro "group_legs" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_div, ofMul_mul, ofMul_one]
             abel))

private theorem add_pair (hν : Active ν) (h : Small ν D f A δ)
    (he : ∀ j : ℕ, j ≤ M → j * ((j.factorial:ℝ) * δ) ≤ ε)
    (hl : Y.length ≤ M) (hx : x ∈ D.centers)
    (hy : ∀ y ∈ Y, y ∈ D.centers) (hn : x ∉ Y)
    (ha : D.zone x a) (hb : D.zone x b) (hd : twoPoint ν (a-b) = A) :
    previous ν f Y * A ≤ corr ν (labels (a::Y.map f) / labels (b::Y)) +
      ε * A^(Y.length+1) := by
  let U := labels (Y.map f) / labels Y
  let V := evaluation b * labels (Y.map f) / labels (a::Y)
  have hg := hν.corr_ginibre U (evaluation a / evaluation b)
  have hv := hν.corr_leg V 1 b (Y.map f) (a::Y) (div_one _)
  have h₁ : U * (evaluation a / evaluation b) =
      labels (a::Y.map f) / labels (b::Y) := by
    simp only [U, labels_cons]
    group_legs
  have h₂ : U / (evaluation a / evaluation b) = V := by
    simp only [U, V, labels_cons]
    group_legs
  have h₃ : V * evaluation a / evaluation b = U := by
    simp only [U, V, labels_cons]
    group_legs
  rw [hν.corr_dipole, hd, h₁, h₂] at hg
  have h₄ : twoPoint ν (b-a) = A := by rw [← neg_sub, hν.twoPoint_neg, hd]
  simp only [corr_one, mul_one, leg_cut, cut_cons, one_mul, hν.corr_dipole, h₃, h₄] at hv
  have hh : corr ν V ≤ corr ν U * A + ε * A^(Y.length+1) := by
    refine hv.trans (add_le_add le_rfl ?_)
    refine le_trans (cut_bound (C := Y.length.factorial * A^Y.length * (δ*A)) ?_) ?_
    · intro c Q hp
      have hlen := hp.length_eq
      rw [List.length_cons] at hlen
      have hsub : ∀ z ∈ Q, z ∈ Y :=
        fun z hz => hp.mem_iff.mpr (List.mem_cons_of_mem _ hz)
      have heq : V * evaluation c / evaluation b = labels (Y.map f) / labels (a::Q) := by
        simp only [V, labels_cons, label_remove hp]
        group_legs
      have hu : corr ν (labels (Y.map f) / labels (a::Q)) ≤
          Y.length.factorial * A ^ Y.length := by
        have hm : (a::Q).length = Y.length := hlen.symm
        refine (plain hν h.pos ((List.length_map ..).trans hm.symm) ?_).trans_eq ?_
        · intro u hu v hv
          obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hu
          have hc := hy y hy'
          have ht : δ*A ≤ A := mul_le_of_le_one_left h.pos.le h.small
          rcases List.mem_cons.mp hv with rfl | hq
          · exact (h.cross y hc x hx (fun e => hn (e ▸ hy')) _ _ (h.choice _ hc).1 ha).trans ht
          rcases eq_or_ne y v with rfl | hne
          · exact (h.diag _ hc).le
          have hv' := hy v (hsub _ hq)
          exact (h.cross y hc v hv' hne _ _ (h.choice _ hc).1 (D.self v hv')).trans ht
        · rw [hm]
      rw [heq]
      have hc := hp.mem_iff.mpr List.mem_cons_self
      have hcy := hy c hc
      exact mul_le_mul hu (h.cross x hx c hcy (fun eq => hn (eq.symm ▸ hc)) _ _ hb (D.self _ hcy))
        (hν.twoPoint_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.pos.le _))
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (he _ hl) (pow_nonneg h.pos.le _))
      rw [pow_succ]
      ring
  change corr ν U * A ≤ _
  linarith only [hg,hh]

private theorem pad_count (hν : Active ν) (h : Small ν D f A δ)
    (he : ∀ j : ℕ, j ≤ M → j * ((j.factorial:ℝ) * δ) ≤ ε)
    (hl : Y.length ≤ M) (hy : ∀ y ∈ Y, y ∈ D.centers) (hn : Y.Nodup) :
    A^Y.length ≤ previous ν f Y + ε * Y.length * A^Y.length := by
  induction Y with
  | nil => simp [previous]
  | cons x Y ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    have ht := hy x List.mem_cons_self
    have hp (y) (h) := hy y (List.mem_cons_of_mem _ h)
    have hl' := (Nat.le_succ _).trans hl
    have hu := add_pair hν h he hl' ht hp hx (h.choice x ht).1 (D.self x ht) (h.diag x ht)
    have hv := mul_le_mul_of_nonneg_right (ih hl' hp hs) h.pos.le
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    change _ ≤ corr ν (labels (f x::Y.map f) / labels (x::Y)) + _
    rw [pow_succ] at hu
    linarith only [hu,hv]

theorem pad_lower (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {ν : State}, Active ν → ∀ {D f A}, Small ν D f A δ →
      ∀ x Y, (x::Y).Nodup → (∀ z ∈ x::Y, z ∈ D.centers) → Y.length ≤ M →
        A^(Y.length+1)/2 ≤ pad ν f x Y := by
  let ε := 1 / (2*((M:ℝ)+1))
  let δ := min 1 (ε / (((M:ℝ)+1)*M.factorial))
  have he : 0 < ε := by unfold ε; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hb (j : ℕ) (hj : j ≤ M) : j * ((j.factorial:ℝ) * δ) ≤ ε := by
    have hp : 0 < ((M:ℝ)+1)*M.factorial := by positivity
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))
      (Nat.cast_le.mpr (Nat.factorial_le hj)) (by positivity) (by positivity)) hd.le).trans ?_
    exact (le_div_iff₀' hp).mp (min_le_right _ _)
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  intro ν hν D f A h x Y hn hs hl
  obtain ⟨hx,hy⟩ := List.nodup_cons.mp hn
  have h₁ := hs x List.mem_cons_self
  have h₂ (y) (h) := hs y (List.mem_cons_of_mem _ h)
  have ht : twoPoint ν (-(f x-x)) = twoPoint ν (f x-x) :=
    StatisticalMechanics.PhaseDiagram.spinTwoPoint_neg hν.regular.reflection.stationary _
  rw [neg_sub,h.diag x h₁] at ht
  have hu := add_pair hν h hb hl h₁ h₂ hx (D.self _ h₁) (h.choice _ h₁).1 ht
  have hv := mul_le_mul_of_nonneg_right (pad_count hν h hb hl h₂ hy) h.pos.le
  have he' : ε * ((Y.length:ℝ)+1) ≤ 1/2 := by
    unfold ε
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [(Nat.cast_le.mpr hl : (Y.length:ℝ) ≤ M)]
  have hw := mul_le_mul_of_nonneg_right he' (pow_nonneg h.pos.le (Y.length+1))
  have hf : pad ν f x Y = corr ν (labels (x::Y.map f) / labels (f x::Y)) := by
    simp only [pad,atSites,labels_cons,labels_nil,mul_one]
    congr 1
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [hf,pow_succ]
  rw [pow_succ] at hu hw
  linarith only [hu,hv,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
