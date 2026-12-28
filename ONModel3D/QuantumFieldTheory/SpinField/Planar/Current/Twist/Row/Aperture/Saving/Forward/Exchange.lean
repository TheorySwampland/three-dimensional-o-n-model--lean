module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Exchange

/-! Exchange two positive exits against a single auxiliary dipole.
Exactly one output contains the extra positive leg. A second, single-leg
exchange bounds that output after both exits have returned to their root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open NonGaussian Bridge Bridge.Arm
open Label.Moment (both both_mono fourier_both)
open Dipole.Label (cut_bound leg_cut)
open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type}

def tips (Z : I × I) := evaluation Z.1 * evaluation Z.2
def joint (Z W : I × I) (T : List I) := tips Z * tips W / labels T
def left (Z : I × I) (T : List I) (i j : I) :=
  tips Z * (evaluation i * evaluation j) / labels T
def right (W : I × I) (a b i j : I) :=
  tips W * evaluation a / (evaluation b * (evaluation i * evaluation j))
def plain (Z : I × I) (i j : I) := tips Z / (evaluation i * evaluation j)
def extra (Z : I × I) (a : I) (T : List I) := tips Z * evaluation a / labels T

local macro "charge_eq" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

theorem partners {a i j : I} {T R : List I} (ht : T.length = 4)
    (hp : (a::T).Perm (i::j::R)) :
    ∃ u v w z, T.Perm [u,v,w,z] ∧
      (((∀ Z, left Z T i j = extra Z a [v,w,z]) ∧
        (∀ W b, right W a b i j = plain W b u)) ∨
       ((∀ Z, left Z T i j = plain Z w z) ∧
        (∀ W b, right W a b i j = extra W a [b,u,v]))) := by
  classical
  by_cases h : a = i ∨ a = j
  · obtain ⟨u,hu,he⟩ : ∃ u, T.Perm (u::R) ∧
        evaluation i * evaluation j = evaluation a * evaluation u := by
      rcases h with rfl|rfl
      · exact ⟨_,hp.cons_inv,rfl⟩
      exact ⟨_,(hp.trans (.swap ..)).cons_inv,mul_comm ..⟩
    obtain ⟨v,w,z,rfl⟩ := List.length_eq_three.mp (show R.length = 3 by
      have := hu.length_eq
      rw [List.length_cons] at this
      omega)
    have hl : labels T = labels [u,v,w,z] := (hu.map evaluation).prod_eq
    refine ⟨_,_,_,_,hu,Or.inl ⟨fun Z => ?_,fun W b => ?_⟩⟩
    · rw [left,he,hl,labels_cons,extra]
      charge_eq
    rw [right,he,plain]
    charge_eq
  have ha : a ∈ R := by
    have := hp.mem_iff.mp List.mem_cons_self
    simp only [List.mem_cons] at this
    exact (this.resolve_left (not_or.mp h).1).resolve_left (not_or.mp h).2
  have hu : T.Perm (i::j::R.erase a) :=
    (hp.trans ((((List.perm_cons_erase ha).cons j).cons i).trans
      (((List.Perm.swap ..).cons i).trans (.swap ..)))).cons_inv
  obtain ⟨w,z,he⟩ := List.length_eq_two.mp (show (R.erase a).length = 2 by
    have := hu.length_eq
    simp only [List.length_cons] at this
    omega)
  rw [he] at hu
  have hl : labels T = labels [i,j,w,z] := (hu.map evaluation).prod_eq
  refine ⟨_,_,_,_,hu,Or.inr ⟨fun Z => ?_,fun W b => ?_⟩⟩
  · simp only [left,hl,labels_cons,labels_nil,plain]
    charge_eq
  simp only [right,extra,labels_cons,labels_nil]
  charge_eq

variable [Fintype I] [Fintype E] (g : Bridge.Graph I E) {p q : I → ℝ}

def kernel (p : I → ℝ) (χ : Charge I) := fourier g.charge (g.weaken p) χ

theorem nonneg (p : I → ℝ) (χ : Charge I) : 0 ≤ kernel g p χ :=
  fourier_nonneg _ (g.weaken_nonneg p) _

theorem mono (h : p ≤ q) (χ : Charge I) : kernel g p χ ≤ kernel g q χ := by
  simp only [kernel, fourier_eq]
  exact comparison _ (g.weaken_nonneg p) (g.weaken_mono h) _ _ _

theorem exchange (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1)
    (Z W : I × I) (T : List I) (a b : I) :
    kernel g (p*q) (joint Z W T) * kernel g (p*q) (evaluation a / evaluation b) ≤
      both (a::T) fun i j => kernel g p (left Z T i j) * kernel g q (right W a b i j) := by
  have he := fourier_both g (g.weaken_nonneg (p*q)) (joint Z W T)
    (evaluation a / evaluation b) W.1 W.2 [Z.1,Z.2,b] (a::T) (by
      simp only [joint,tips,labels_cons,labels_nil]
      charge_eq)
  refine he.trans (both_mono fun i _ j _ => ?_)
  have hl : joint Z W T * (evaluation i * evaluation j) / (evaluation W.1 * evaluation W.2)
      = left Z T i j := by unfold joint left tips; charge_eq
  have hr : evaluation a / evaluation b * (evaluation W.1 * evaluation W.2) /
      (evaluation i * evaluation j) = right W a b i j := by unfold right tips; charge_eq
  rw [hl,hr]
  have h₁ : p*q ≤ p := fun x => mul_le_of_le_one_right (hp x) (hv x)
  have h₂ : p*q ≤ q := fun x => mul_le_of_le_one_left (hq x) (hu x)
  exact mul_le_mul (mono g h₁ _) (mono g h₂ _) (nonneg g _ _) (nonneg g _ _)

theorem triple {T : List I} (ht : T.length = 3) (q : I → ℝ) (x a b : I) {M N : ℝ}
    (h₁ : ∀ u ∈ T, kernel g q (plain (x,x) b u) ≤ M)
    (h₂ : ∀ u ∈ T, ∀ v ∈ T, kernel g q (plain (x,a) u v) ≤ N) :
    kernel g q (extra (x,x) a T) * kernel g q (evaluation x / evaluation b) ≤
      3 * (M * N) := by
  have he := fourier_leg g (g.weaken_nonneg q) (extra (x,x) a T)
    (evaluation x / evaluation b) x [a,b] T (by
      simp only [extra,tips,labels_cons,labels_nil]
      charge_eq)
  rw [leg_cut] at he
  refine he.trans ((cut_bound (C := M*N) ?_).trans_eq (by rw [ht,Nat.cast_ofNat]))
  intro i R hi
  obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp (show R.length = 2 by
    have := hi.length_eq
    rw [List.length_cons] at this
    omega)
  have ht' : labels T = labels [i,u,v] := (hi.map evaluation).prod_eq
  have ha : extra (x,x) a T * evaluation i / evaluation x = plain (x,a) u v := by
    simp only [extra,ht',plain,tips,labels_cons,labels_nil]
    charge_eq
  have hb : evaluation x / evaluation b * evaluation x / evaluation i = plain (x,x) b i := by
    simp only [plain,tips]
    charge_eq
  rw [ha,hb,mul_comm]
  have hm := h₁ i (hi.mem_iff.mpr (by simp))
  exact mul_le_mul hm (h₂ u (hi.mem_iff.mpr (by simp)) v (hi.mem_iff.mpr (by simp)))
    (nonneg g _ _) ((nonneg g _ _).trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
