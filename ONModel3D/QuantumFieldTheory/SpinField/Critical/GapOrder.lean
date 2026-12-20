module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.GapInput
import Mathlib.Data.Fin.Tuple.Sort

/-! Arrange the centers by one coordinate and keep three quarters
of every ordered separation after smearing the two points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt insertionRow_natDist_eq_abs_sub)

variable {n : ℕ} {t ε : ℝ}

private theorem monotone_sub_step (v : Fin n → ℝ) (hv : Monotone v)
    (ht : ∀ a b, a ≠ b → t ≤ |v a - v b|) :
    Monotone (fun i => v i - t * (i.val:ℝ)) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    refine Fin.monotone_iff_le_succ.mpr fun a => ?_
    have h := ht a.succ a.castSucc Fin.castSucc_lt_succ.ne'
    rw [abs_of_nonneg (sub_nonneg.mpr (hv Fin.castSucc_lt_succ.le))] at h
    simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    linarith

theorem exists_gap_order (u : Fin n → ℝ) (ht : ∀ a b, a ≠ b → t ≤ |u a - u b|) :
    ∃ e : Equiv.Perm (Fin n), ∀ a b, t * |(b.val:ℝ) - a.val| ≤ |u (e a) - u (e b)| := by
  let e := Tuple.sort u
  have hv : Monotone (fun i => u (e i)) := Tuple.monotone_sort _
  have h := monotone_sub_step (fun i => u (e i)) hv (fun a b hab =>
    ht _ _ (e.injective.ne hab))
  refine ⟨e,fun a b => ?_⟩
  rcases le_total a b with hab | hba
  · have hl : (a.val:ℝ) ≤ b.val := by exact_mod_cast hab
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonpos (sub_nonpos.mpr (hv hab))]
    linarith only [h hab]
  · have hl : (b.val:ℝ) ≤ a.val := by exact_mod_cast hba
    rw [abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonneg (sub_nonneg.mpr (hv hba))]
    linarith only [h hba]

theorem gap_order_bumps {x : Config 2 n} {f : Fin n → RealTest} (i : Fin 3)
    (ht : 0 < t) (hε : ε ≤ t/8) (hf : ∀ j, IsUnitBumpAt (f j) (x j) ε)
    (hx : ∀ a b, a ≠ b → t ≤ |x a i - x b i|) :
    ∃ e : Equiv.Perm (Fin n), ∀ a b, a ≠ b → ∀ y z, f (e a) y ≠ 0 → f (e b) z ≠ 0 →
      3/4 * t * |(b.val:ℝ) - a.val| ≤ dist y z := by
  obtain ⟨e,he⟩ := exists_gap_order (fun j => x j i) hx
  refine ⟨e,fun a b hab y z hy hz => ?_⟩
  have h1 := Metric.mem_closedBall.mp ((hf (e a)).support hy)
  have h2 := Metric.mem_closedBall.mp ((hf (e b)).support hz)
  have h3 := dist_triangle4_left y z (x (e a)) (x (e b))
  have h4 := dist_le_pi_dist (x (e a)) (x (e b)) i
  rw [Real.dist_eq] at h4
  have hgap : (1:ℝ) ≤ |(b.val:ℝ) - a.val| := by
    rw [← insertionRow_natDist_eq_abs_sub a b]
    exact_mod_cast (Nat.dist_pos_of_ne (fun h => hab (Fin.ext h)))
  linarith only [he a b,h1,h2,h3,h4,hε,mul_le_mul_of_nonneg_left hgap ht.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
