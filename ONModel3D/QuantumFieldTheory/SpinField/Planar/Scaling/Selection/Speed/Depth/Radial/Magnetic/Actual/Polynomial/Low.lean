module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Curve
import Mathlib.Tactic.Ring

/-! The contribution of a homogeneous nonlinear map at degree
n+1 depends only on degrees up to n. Compare both extractions on
one ordered expansion, padding the shorter input by zeros. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Finset Reference
open Update.Power (Pair Form extract extract_sum recover update update_form)
open Jet (curve)
open scoped Classical

variable {A : Type} {s d N n M k : ℕ}
    {P : Pair A s → Pair A s} (v : ℕ → Pair A s)

def degree (w : Fin d → Fin N) := ∑ j, ((w j).val+1)

theorem limits (w : Fin d → Fin N) : d ≤ degree w ∧ degree w ≤ d*N := by
  constructor
  · simp only [degree,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    exact Nat.le_add_left _ _
  refine (sum_le_sum (g := fun _ => N) (fun i _ => (w i).isLt)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem short (w : Fin (d+2) → Fin N) (h : degree w = n+1) (i : Fin (d+2)) :
    (w i).val < n := by
  have he := single_le_sum (f := fun j => (w j).val) (fun j _ => Nat.zero_le _) (mem_univ i)
  simp only [degree,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  omega

def mask (n : ℕ) (i : Fin N) : ℝ := if i.val < n then 1 else 0

theorem pad (hn : n ≤ N) (t : ℝ) :
    curve v n t = ∑ i : Fin N, (t^(i.val+1)*mask n i) • v i.val := by
  have he : (range N).filter (· < n) = range n := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  unfold curve mask
  rw [Fin.sum_univ_eq_sum_range (fun i => t^(i+1) • v i),
    Fin.sum_univ_eq_sum_range (fun i => (t^(i+1)*(if i < n then 1 else 0:ℝ)) • v i)]
  rw [← he,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem common (hp : Form d P) (N : ℕ) :
    ∃ U : (Fin d → Fin N) → Pair A s, ∀ n ≤ N, ∀ t : ℝ,
      P (curve v n t) = ∑ w, t^degree w • ((∏ j, mask n (w j)) • U w) := by
  obtain ⟨U,hU⟩ := hp (fun i : Fin N => v i.val)
  refine ⟨U,fun n hn t => ?_⟩
  rw [pad v hn,hU]
  simp only [degree,prod_mul_distrib,prod_pow_eq_pow_sum,smul_smul]

theorem extract_eq (hp : Form d P) (hM : d*N ≤ M) (hM' : d*N ≤ k) (j : ℕ) :
    extract M j (fun t => P (curve v N t)) = extract k j (fun t => P (curve v N t)) := by
  obtain ⟨U,hU⟩ := common v hp N
  have h₁ (w : Fin d → Fin N) : degree w ≤ M := (limits w).2.trans hM
  have h₂ (w : Fin d → Fin N) : degree w ≤ k := (limits w).2.trans hM'
  simp_rw [hU N le_rfl]
  rw [extract_sum h₁,extract_sum h₂]

theorem low (hp : Form (d+2) P) (hM : (d+2)*N ≤ M) (hn : n ≤ N) :
    extract M (n+1) (fun t => P (curve v N t)) =
      extract M (n+1) (fun t => P (curve v n t)) := by
  obtain ⟨U,hU⟩ := common v hp N
  have h₁ (w : Fin (d+2) → Fin N) : degree w ≤ M := (limits w).2.trans hM
  simp_rw [hU N le_rfl,hU n hn]
  rw [extract_sum h₁,extract_sum h₁]
  refine sum_congr rfl fun w hw => ?_
  have h₂ : ∀ i, (w i).val < n := short w (mem_filter.mp hw).2
  have h₃ : ∀ i, (w i).val < N := fun i => (w i).isLt
  simp only [mask,h₂,h₃,ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
