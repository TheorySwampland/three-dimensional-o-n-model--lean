module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Joint

/-! Identify all retained marked forcing coefficients and bound the degree of the remaining terms before sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical
open Actual.Polynomial (degree limits short mask pad)

variable {A : Type} {s d N n M k D : ℕ}
    {P : Input A s → Pair A s} (u v : ℕ → Pair A s)

variable (T : ℕ → Input A s → Pair A s)

def part (D N M k : ℕ) := ∑ d ∈ range D, extract M k (fun x => T d (joint u v N x))

def tail (D N : ℕ) (t : ℝ) :=
  let M := (D+1)*N
  ∑ k ∈ range (M+1) \ range (N+1), t^(k-(N+1)) • part u v T D N M k

theorem part_eq (hT : ∀ d, Form (d+2) (T d))
    (hM : (D+1)*N ≤ M) (hn : n ≤ N) (hD : N ≤ D) :
    part u v T D N M (n+1) =
      ∑ d ∈ range n, extract ((n+1)^2) (n+1) (fun x => T d (joint u v n x)) := by
  have h₀ (d : ℕ) (hd : d < D) : (d+2)*N ≤ M :=
    (Nat.mul_le_mul_right _ (by omega : d+2 ≤ D+1)).trans hM
  unfold part
  refine (sum_subset (range_mono (hn.trans hD)) (f := fun d =>
    extract M (n+1) (fun x => T d (joint u v N x))) ?_).symm.trans ?_
  · intro d hd hn'
    have hd' := mem_range.mp hd
    have hn'' := mt mem_range.mpr hn'
    exact vanish u v (hT d) (h₀ d hd') (by omega)
  refine sum_congr rfl fun d hd => ?_
  have hd' := mem_range.mp hd
  exact low u v (hT d) (h₀ d (by omega)) hn hd'

theorem decomposition (hT : ∀ d, Form (d+2) (T d)) (hD : N ≤ D) (t : ℝ) :
    (∑ d ∈ range D, T d (joint u v N t)) -
      curve (fun n => ∑ d ∈ range n,
        extract ((n+1)^2) (n+1) (fun x => T d (joint u v n x))) N t =
      t^(N+1) • tail u v T D N t := by
  let M := (D+1)*N
  have h₀ (d : ℕ) (hd : d ∈ range D) : (d+2)*N ≤ M :=
    Nat.mul_le_mul_right _ (by have := mem_range.mp hd; omega : d+2 ≤ D+1)
  have h₁ : (∑ d ∈ range D, T d (joint u v N t)) =
      ∑ k ∈ range (M+1), t^k • part u v T D N M k := by
    simp only [part,smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨L,hL⟩ := common u v (hT d) N
    exact recover (fun w : Fin (d+2) → Fin N => (limits w).2.trans (h₀ d hd)) _ (hL N le_rfl) t
  have h₂ : part u v T D N M 0 = 0 :=
    sum_eq_zero fun d hd => vanish u v (hT d) (h₀ d hd) (by omega)
  have hn : N ≤ M := Nat.le_mul_of_pos_left _ (Nat.succ_pos D)
  have he : ∑ k ∈ range (N+1), t^k • part u v T D N M k =
      curve (fun n => ∑ d ∈ range n,
        extract ((n+1)^2) (n+1) (fun x => T d (joint u v n x))) N t := by
    rw [sum_range_succ',h₂,smul_zero,add_zero,curve]
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => congrArg (fun x => t^(i.val+1) • x)
      (part_eq u v T hT le_rfl i.isLt.le hD)
  rw [h₁,← he,← sum_sdiff_eq_sub (range_mono (Nat.succ_le_succ hn)),tail,smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hi).2)
  rw [smul_smul,← pow_add,Nat.add_sub_of_le hi']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
