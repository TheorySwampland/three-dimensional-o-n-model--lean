module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Single

/-!
# Rewriting finite sums of magnetic words
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace Expansion

open Filter Fold

variable {m n l : ℕ} {C : ℝ}

theorem scale_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) :
    0 ≤ scale ν r := Real.sqrt_nonneg _

theorem word_mono (hX : Word ν n r X) (h : n ≤ l) : Word ν l r X := by
  obtain ⟨k,hk,i,w,hw,rfl⟩ := hX
  refine ⟨k, hk.trans h, i, w, fun j x hx => (hw j x hx).trans ?_, rfl⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (scale_nonneg _ _)

theorem mono (hX : X ∈ polynomial ν n r) (h : n ≤ l) : X ∈ polynomial ν l r := by
  obtain ⟨k,hk,a,Z,ha,hZ,rfl⟩ := hX
  exact ⟨k, hk.trans h, a, Z, fun j => (ha j).trans (Nat.cast_le.mpr h),
    fun j => word_mono (hZ j) h, rfl⟩

theorem add (hX : X ∈ polynomial ν n r) (hY : Y ∈ polynomial ν l r) :
    X + Y ∈ polynomial ν (n+l) r := by
  obtain ⟨k,hk,a,A,ha,hA,rfl⟩ := hX
  obtain ⟨j,hj,b,B,hb,hB,rfl⟩ := hY
  refine ⟨k+j, Nat.add_le_add hk hj, Fin.append a b, Fin.append A B, ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [Fin.append_left]
      exact (ha i).trans (Nat.cast_le.mpr (by omega))
    · rw [Fin.append_right]
      exact (hb i).trans (Nat.cast_le.mpr (by omega))
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [Fin.append_left]
      exact word_mono (hA i) (by omega)
    · rw [Fin.append_right]
      exact word_mono (hB i) (by omega)
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem smul (hX : X ∈ polynomial ν n r) {b : ℝ} (hb : |b| ≤ 1) :
    b • X ∈ polynomial ν n r := by
  obtain ⟨k,hk,a,A,ha,hA,rfl⟩ := hX
  refine ⟨k,hk, fun i => b * a i, A, fun i => ?_, hA, ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (ha i)
  · simp only [Finset.smul_sum, smul_smul]

theorem const {b : ℝ} (hb : |b| ≤ n) (hn : 1 ≤ n) :
    (fun _ => b) ∈ polynomial ν n r := by
  refine ⟨1,hn, fun _ => b, fun _ => 1, fun _ => hb, ?_, ?_⟩
  · intro _
    refine ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simp
  · ext σ
    rw [Fin.sum_univ_one]
    exact (mul_one _).symm

theorem word_mul (hX : Word ν n r X) {w : Site → ℝ} {i : Fin 2}
    (hw : ∀ x, |w x| ≤ ((n+1:ℕ):ℝ)/scale ν (3*r)) :
    Word ν (n+1) r (X * Signal.field (box (3*r)) w i) := by
  obtain ⟨k,hk,j,v,hv,rfl⟩ := hX
  refine ⟨k+1, Nat.succ_le_succ hk, Fin.snoc j i, Fin.snoc v w, ?_, ?_⟩
  · refine Fin.lastCases (fun x _ => ?_) (fun l x hx => ?_)
    · rw [Fin.snoc_last]
      exact hw x
    · rw [Fin.snoc_castSucc]
      exact (hv l x hx).trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ n)) (scale_nonneg _ _))
  · rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem mul_signal (hX : X ∈ polynomial ν n r) (W : Window ν C m r) (i : Fin m)
    (hC : C ≤ ((n+1:ℕ):ℝ)) :
    X * (fun σ => W.signal σ i) ∈ polynomial ν (n+1) r := by
  obtain ⟨k,hk,a,A,ha,hA,rfl⟩ := hX
  refine ⟨k,hk.trans (Nat.le_succ n), a, fun j => A j * Signal.field (box (3*r))
    (W.weight i) (W.color i), fun j => (ha j).trans (Nat.cast_le.mpr (Nat.le_succ n)), ?_, ?_⟩
  · exact fun j => word_mul (hA j) fun x =>
      (W.bound i x).trans (div_le_div_of_nonneg_right hC (scale_nonneg _ _))
  · simp only [Finset.sum_mul, smul_mul_assoc]
    rfl

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
