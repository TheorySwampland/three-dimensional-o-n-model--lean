module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Low
import Mathlib.Tactic.Ring

/-! Separate the higher terms of the finite substitution from the
terms already present in the source of the truncated solve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Finset Reference
open Update.Power (Pair Form extract extract_sum recover update update_form)
open Jet (curve)
open scoped Classical

variable {A : Type} {s d N n M k : ℕ}
    {P : Pair A s → Pair A s} (v : ℕ → Pair A s)

theorem vanish (hp : Form d P) (hM : d*N ≤ M) (hk : k < d) :
    extract M k (fun t => P (curve v N t)) = 0 := by
  obtain ⟨U,hU⟩ := common v hp N
  have h₁ (w : Fin d → Fin N) : degree w ≤ M := (limits w).2.trans hM
  simp_rw [hU N le_rfl]
  rw [extract_sum h₁]
  refine sum_eq_zero fun w hw => ?_
  have := (mem_filter.mp hw).2
  have := (limits w).1
  omega

theorem recover_curve (hp : Form d P) (hM : d*N ≤ M) (t : ℝ) :
    P (curve v N t) = ∑ k ∈ range (M+1), t^k • extract M k (fun x => P (curve v N x)) := by
  obtain ⟨U,hU⟩ := common v hp N
  exact recover (fun w : Fin d → Fin N => (limits w).2.trans hM) _ (hU N le_rfl) t

variable {D : ℕ} (T : ℕ → Pair A s → Pair A s)

def part {D : ℕ} (N M k : ℕ) :=
  ∑ d ∈ range D, extract M k (fun x => T d (curve v N x))

def pieces (T : ℕ → Pair A s → Pair A s) (D : ℕ) (x : Pair A s) :=
  ∑ d ∈ range D, T d x

theorem part_eq (hT : ∀ d, Form (d+2) (T d)) (hM : (D+1)*N ≤ M) (hn : n ≤ N) (hD : N ≤ D) :
    part v T (D := D) N M (n+1) =
      ∑ d ∈ range n, extract ((n+1)^2) (n+1) (fun t => T d (curve v n t)) := by
  have h₀ (d : ℕ) (hd : d < D) : (d+2)*N ≤ M :=
    (Nat.mul_le_mul_right _ (by omega : d+2 ≤ D+1)).trans hM
  unfold part
  refine (sum_subset (range_mono (hn.trans hD)) (f := fun d =>
    extract M (n+1) (fun x => T d (curve v N x))) ?_).symm.trans ?_
  · intro d hd hn'
    have hd' := mem_range.mp hd
    have hn'' := mt mem_range.mpr hn'
    exact vanish v (hT d) (h₀ d hd') (by omega)
  refine sum_congr rfl fun d hd => ?_
  have hd' := mem_range.mp hd
  rw [low v (hT d) (h₀ d (by omega)) hn]
  refine extract_eq v (hT d) ((Nat.mul_le_mul_left _ hn).trans (h₀ d (by omega))) ?_ _
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem decomposition (hT : ∀ d, Form (d+2) (T d)) (hM : (D+1)*N ≤ M) (hD : N ≤ D) (t : ℝ) :
    pieces T D (curve v N t) -
      curve (fun n => ∑ d ∈ range n,
        extract ((n+1)^2) (n+1) (fun x => T d (curve v n x))) N t =
      ∑ k ∈ range (M+1) \ range (N+1), t^k • part v T (D := D) N M k := by
  have h₀ (d : ℕ) (hd : d ∈ range D) : (d+2)*N ≤ M :=
    (Nat.mul_le_mul_right _ (by have := mem_range.mp hd; omega : d+2 ≤ D+1)).trans hM
  have h₁ : pieces T D (curve v N t) =
      ∑ k ∈ range (M+1), t^k • part v T (D := D) N M k := by
    simp only [part,smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d hd => recover_curve v (hT d) (h₀ d hd) t
  have h₂ : part v T (D := D) N M 0 = 0 :=
    sum_eq_zero fun d hd => vanish v (hT d) (h₀ d hd) (by omega)
  have hn : N ≤ M := (Nat.le_mul_of_pos_left _ (Nat.succ_pos D)).trans hM
  rw [h₁,sum_sdiff_eq_sub (range_mono (Nat.succ_le_succ hn))]
  congr 1
  rw [sum_range_succ',h₂,smul_zero,add_zero,curve]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => congrArg (fun u => t^(i.val+1) • u)
    (part_eq v T hT hM i.isLt.le hD).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
