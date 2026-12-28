module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Exchange

/-! The ordered choices with two distinguished occurrences. The same
finite sum applies to one or two auxiliary dipoles and arbitrary
coincidences among the remote negative labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open NonGaussian Bridge Bridge.Arm
open Label.Moment (both both_mono fourier_both)
open Dipole.Label (cut cut_cons cut_nil leg_cut)
open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type}

def choices : List I → List (I × I)
  | [] => []
  | a::L => L.map (fun b => (a,b)) ++ L.map (fun b => (b,a)) ++ choices L

theorem choice_count (L : List I) : (choices L).length = L.length * (L.length - 1) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [choices, List.length_append, List.length_map, List.length_cons, ih,
      Nat.add_sub_cancel]
    cases L.length with
    | zero => rfl
    | succ n => simp; ring

theorem choice_perm {L : List I} {p : I × I} (hp : p ∈ choices L) :
    ∃ R, L.Perm (p.1::p.2::R) := by
  classical
  induction L with
  | nil => simp [choices] at hp
  | cons a L ih =>
    simp only [choices, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨b,hb,rfl⟩|⟨b,hb,rfl⟩)|hp
    · exact ⟨_,(List.perm_cons_erase hb).cons a⟩
    · exact ⟨_,((List.perm_cons_erase hb).cons a).trans (.swap ..)⟩
    obtain ⟨R,hR⟩ := ih hp
    exact ⟨a::R,((hR.cons a).trans (.swap ..)).trans ((List.Perm.swap ..).cons _)⟩

theorem cut_plus (L : List I) (F H : I → List I → ℝ) :
    cut L (fun a T => F a T + H a T) = cut L F + cut L H := by
  induction L generalizing F H with
  | nil => simp
  | cons a L ih =>
    rw [cut_cons,cut_cons,cut_cons,ih (fun b R => F b (a::R)) (fun b R => H b (a::R))]
    ring

theorem both_eq (L : List I) (F : I → I → ℝ) :
    both L F = ∑ i : Fin (choices L).length, F ((choices L).get i).1 ((choices L).get i).2 := by
  have he : both L F = ((choices L).map (fun p => F p.1 p.2)).sum := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      unfold both at ih ⊢
      rw [cut_cons]
      simp only [legSum_cons]
      rw [cut_plus (F := fun b _ => F b a) (H := fun b T => legSum T (F b)),ih,← leg_cut]
      simp only [choices, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        legSum, add_assoc]
  rw [he, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

def output (Z : I × I) (A B : List I) : Charge I :=
  tips Z * labels A / labels B

def ends (U V : I × I) : List I := [U.1,U.2,V.1,V.2]

def Balanced (T A B L N : List I) : Prop :=
  labels T * (labels A / labels B) = labels L / labels N

variable [Fintype I] [Fintype E] (g : Bridge.Graph I E) {p q : I → ℝ}

local macro "charge_eq" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

theorem split {T A B L N : List I} (he : Balanced T A B L N)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1) (Z W : I × I) :
    kernel g (p*q) (joint Z W T) * kernel g (p*q) (labels A / labels B) ≤
      both L fun i j => kernel g p (output Z [i,j] T) *
        kernel g q (output W A (i::j::B)) := by
  have hq' : joint Z W T / (labels A / labels B) =
      evaluation W.1 * (labels (W.2::([Z.1,Z.2]++N)) / labels L) := by
    have h : joint Z W T / (labels A / labels B) =
        tips Z * tips W / (labels T * (labels A / labels B)) := by unfold joint; charge_eq
    rw [h,show labels T * (labels A / labels B) = _ from he]
    simp only [tips, List.cons_append, List.nil_append, labels_cons]
    charge_eq
  have hh := fourier_both g (g.weaken_nonneg (p*q)) (joint Z W T) (labels A / labels B)
    W.1 W.2 ([Z.1,Z.2]++N) L hq'
  refine hh.trans (both_mono fun i _ j _ => ?_)
  have hl : joint Z W T * (evaluation i * evaluation j) / (evaluation W.1 * evaluation W.2)
      = output Z [i,j] T := by
    simp only [joint,output,tips,labels_cons,labels_nil]
    charge_eq
  have hr : labels A / labels B * (evaluation W.1 * evaluation W.2) /
      (evaluation i * evaluation j) = output W A (i::j::B) := by
    simp only [output,tips,labels_cons]
    charge_eq
  rw [hl,hr]
  have h₁ : p*q ≤ p := fun x => mul_le_of_le_one_right (hp x) (hv x)
  have h₂ : p*q ≤ q := fun x => mul_le_of_le_one_left (hq x) (hu x)
  exact mul_le_mul (mono g h₁ _) (mono g h₂ _) (nonneg g _ _) (nonneg g _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
