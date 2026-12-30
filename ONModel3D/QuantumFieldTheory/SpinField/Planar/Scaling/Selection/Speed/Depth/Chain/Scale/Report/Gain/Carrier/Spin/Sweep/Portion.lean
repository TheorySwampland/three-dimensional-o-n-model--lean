module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.History
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the actual column expansion in the detector sum, retaining
the separate contribution of the small layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset Real MeasureTheory Reference
open Selection.Meet.Reading (Hilbert)
open Selection.Meet (PositiveScale depth)
open Recovery.Letter (Word)
open Feedback (summed)
open Couple (solve total)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

namespace History

variable [Fintype I] {q : ℕ → Letters A} {H : History I q}
    {h : ∀ j S x, 0 < entries (q j) S x} {hh : ∀ j, Homogeneous (q j)}
    {V : ℕ → ∀ l, Word A l → ℝ} {k n : ℕ} {d D r y B : ℝ}

private theorem split_representation {p : Letters A} {J : ℕ} {a : ℕ → I → ℝ}
    {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p} {W : ℕ → Hilbert p} {g : ℕ → I → ∀ r, Word A r → ℝ}
    {w : ℕ → ∀ r, Word A r → ℝ} {G ρ : ℕ → ℝ} (hd : 0 < d) (hk : 1 ≤ k)
    (hg : ∀ i < J, ∀ x, Decays p (2*k) d (G i) (g i x))
    (hL : ∀ i < J, ∀ x, summed p (g i x) = L i (Pi.single x 1))
    (hw : ∀ i ≤ J, Decays p (2*k) d (ρ i) (w i)) (hW : ∀ i ≤ J, summed p (w i) = W i) :
    Decays p (2*k) d (∑ i ∈ range J, Fintype.card I*(G i*‖a i‖)+∑ i ∈ range (J+1), ρ i)
      ((∑ i ∈ range J, ∑ x, a i x • g i x)+∑ i ∈ range (J+1), w i) ∧
    summed p ((∑ i ∈ range J, ∑ x, a i x • g i x)+∑ i ∈ range (J+1), w i) = ∑ i ∈ range J, L i (a i)+∑ i ∈ range (J+1), W i := by
  let u (i : ℕ) := ∑ x, a i x • g i x
  have hx (i : ℕ) (hi : i < J) (x : I) (_ : x ∈ univ) :
      Decays p (2*k) d (|a i x| * G i) (a i x • g i x) := (hg i hi x).scale _
  have hu (i : ℕ) (hi : i ∈ range J) : Decays p (2*k) d (Fintype.card I*(G i*‖a i‖)) (u i) := by
    refine (Decays.sum (hx i (mem_range.mp hi)) (by omega)).mono le_rfl le_rfl ?_
    refine (sum_le_card_nsmul univ _ (G i*‖a i‖) fun x _ => ?_).trans_eq ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (a i) x) (hg i (mem_range.mp hi) x).nonneg
    · rw [card_univ,nsmul_eq_mul]
  have hu' (i : ℕ) (hi : i ∈ range J) : summed p (u i) = L i (a i) := by
    rw [summed_sum (hx i (mem_range.mp hi)) hd hk,LinearMap.pi_apply_eq_sum_univ (L i) (a i)]
    refine sum_congr rfl fun x _ => ?_
    rw [summed_scale,hL i (mem_range.mp hi)]
    congr 2
    funext y
    simp only [Pi.single_apply,eq_comm]
  have hw' (i : ℕ) (hi : i ∈ range (J+1)) := hw i (Nat.le_of_lt_succ (mem_range.mp hi))
  let v (i : Bool) := if i then ∑ i ∈ range J, u i else ∑ i ∈ range (J+1), w i
  let E (i : Bool) := if i then ∑ i ∈ range J, Fintype.card I*(G i*‖a i‖) else ∑ i ∈ range (J+1), ρ i
  have hv (i : Bool) (_ : i ∈ univ) : Decays p (2*k) d (E i) (v i) := by
    cases i
    · exact Decays.sum hw' (by omega)
    · exact Decays.sum hu (by omega)
  have he : ∑ i, v i = (∑ i ∈ range J, ∑ x, a i x • g i x)+∑ i ∈ range (J+1), w i := by
    rw [Fintype.sum_bool]
    rfl
  rw [← he]
  constructor
  · simpa only [Fintype.sum_bool] using! Decays.sum hv (by omega)
  · rw [summed_sum hv hd hk,Fintype.sum_bool]
    refine congrArg₂ (· + ·) ((summed_sum hu hd hk).trans (sum_congr rfl hu')) ?_
    exact (summed_sum hw' hd hk).trans (sum_congr rfl fun i hi =>
      hW i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem Estimates.measured (e : H.Estimates h k n d D r y)
    (hk : 1 ≤ k) (hd : 0 < d) (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    {j : ℕ} (hj : j ≤ n) :
    Decays (q j) (2*k) d (H.expense D r y j) (H.portion h j + H.remainder j) ∧
    summed (q j) (H.portion h j + H.remainder j) = total H.M H.L H.b H.W j := by
  have hu (i) (hi : i < j) (x : I) := Contact.summed_canon (h j) hk hd (e.layer j hj i hi x)
  obtain ⟨hf,he⟩ := split_representation (a := solve H.M H.b) (L := fun i => H.L i j)
    (W := fun i => H.W i j) (g := fun i x => canon (h j) (H.L i j (Pi.single x 1)))
    (w := fun i => H.w i j) (G := fun i => D*r^(j-i)) (ρ := fun i => charge D r y i j) hd hk
    (e.layer j hj) hu (fun i hi => (e.retained j hj i hi).1) (fun i hi => (e.retained j hj i hi).2)
  refine ⟨hf.mono le_rfl le_rfl ?_,he⟩
  unfold expense
  refine add_le_add ?_ le_rfl
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hD.le (pow_le_one₀ hr.1.le hr.2.le)) (norm_nonneg _))
    (Nat.cast_nonneg _)

theorem Estimates.modulo {P : ℝ} (e : H.Estimates h k n d D r y) (a : H.Related hh V k n d P B)
    (hk : 1 ≤ k) (hd : 0 < d) (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    {j : ℕ} (hj : j ≤ n) {A₀ S : ℝ} (hA : P ≤ A₀) (hB : B ≤ A₀)
    (he : H.expense D r y j ≤ A₀) (hS : ∑ i ∈ range (j+1), charge D r y i j ≤ S) :
    Decays (q j) (2*k) d A₀ (V j) ∧
    Decays (q j) (2*k) d A₀ (H.portion h j + H.remainder j) ∧
    Feedback.Modulo (hh j) k 27 d A₀ (V j) (H.portion h j + H.remainder j) ∧
    Decays (q j) (2*k) d S (H.remainder j) := by
  obtain ⟨hf,heq⟩ := e.measured hk hd hD hr hj
  refine ⟨(a.decay j hj).mono le_rfl le_rfl hA,hf.mono le_rfl le_rfl he,
    Couple.Shifts.modulo ?_,?_⟩
  · rw [heq]
    exact (a.shifts j hj).mono le_rfl le_rfl hB
  have hw (i) (hi : i ∈ range (j+1)) := (e.retained j hj i (Nat.le_of_lt_succ (mem_range.mp hi))).1
  exact (Decays.sum hw (by omega)).mono le_rfl le_rfl hS

end History
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
