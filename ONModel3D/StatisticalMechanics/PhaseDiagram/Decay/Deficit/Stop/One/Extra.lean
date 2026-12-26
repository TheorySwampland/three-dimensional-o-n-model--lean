module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Tiny
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Shift

/-! The extra noise on one column. Conditional Cauchy uses the square of the added signal,
with the same marks as the diagonal pair block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (Mark Snapshot Layout)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w u p δ b C : ℝ}
  {Λ : Scale ↥(slab s w R)}
  {k : Fin K} {ξ : Record K} {a : Mark R → ℝ}

namespace Column

section

variable {V : Type} (B : Column S V)

def plain (F : Ω → ℝ) (ξ : Record K) (k : Fin K) (a : Entry V) (_ : Unit) : ℝ :=
  T.single B.Q F k ξ a

def extra : Stream K V := fun ξ k a _ =>
  Low.upTo (S.time ξ) k (T.extraRead B.Q B.F k ξ (B.v k ξ) a)

def energy (ξ : Record K) (k : Fin K) :=
  √(T.mean k.val ξ fun ω => B.v k ξ ω ^ 2)

theorem energy_sq (ξ : Record K) (k : Fin K) :
    B.energy ξ k ^ 2 = T.mean k.val ξ fun ω => B.v k ξ ω ^ 2 :=
  Real.sq_sqrt (T.mean_nonneg fun _ => sq_nonneg _)

end

variable (B : Column S ↥(slab s w R))

theorem plain_le (hs : Snapshot T B.Q B.site m J Λ k ξ δ C a)
    {F : Ω → ℝ} (hF : Walk.Tame μ F) {e : ℝ} (he : 0 ≤ e)
    (he' : T.mean k.val ξ (fun ω => F ω ^ 2) ≤ e ^ 2) (U : Mark R) :
    norm 4 (Lift.cellRows B.site m J Λ (U.label s w) k (B.plain F ξ k)) ≤ e * a U := by
  have h₁ := T.single_sq_le (Joint.present B.site m J Λ k (U.label s w)) Report.table B.hQ hF k.val ξ
  rw [Joint.group_present] at h₁
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg he (hs.nonneg _)) ?_
  rw [unit_sq,mul_pow]
  refine le_trans (le_of_eq ?_) (h₁.trans (mul_le_mul he'
    ((top_le_norm (by norm_num : (1:ℝ) ≤ 4) _).trans (Real.sqrt_le_iff.mp (hs.bound U)).2)
    (top_nonneg _) (sq_nonneg _)))
  refine sum_congr rfl fun x _ => ?_
  simp only [Lift.cellRows,of_apply,plain,Joint.present]
  split_ifs <;> simp

theorem extra_le (hs : Snapshot T B.Q B.site m J Λ k ξ δ C a)
    (hl : k.val < S.time ξ) (U : Mark R) :
    norm 4 (Lift.cellRows B.site m J Λ (U.label s w) k (B.extra ξ k)) ≤
      2 * B.energy ξ k * a U := by
  let f := fun ω => B.v k ξ ω * B.F ω
  let z := T.mean k.val ξ (B.v k ξ)
  have hv := B.hv k ξ
  have h₁ : T.mean k.val ξ (fun ω => f ω ^ 2) ≤ B.energy ξ k ^ 2 := by
    rw [energy_sq]
    refine T.mean_mono (hv.mul B.hF).sq hv.sq fun ω => ?_
    rw [mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (B.bounded _)
  have h₂ : |z| ≤ B.energy ξ k := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    have h := T.mean_mul_sq_le (k := k.val) (ξ := ξ) hv (Walk.Tame.const 1)
    simpa only [mul_one,one_pow,Walk.mean_one hs.mass] using h
  let M := fun F => Lift.cellRows B.site m J Λ (U.label s w) k (B.plain F ξ k)
  have h₃ : Lift.cellRows B.site m J Λ (U.label s w) k (B.extra ξ k) =
      M f + (-z) • M B.F := by
    ext x c
    simp only [M,Lift.cellRows,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      extra,Low.upTo_of_lt hl,Walk.extraRead,plain,z,f]
    split_ifs <;> ring
  have h₄ := B.plain_le hs (hv.mul B.hF) (Real.sqrt_nonneg _) h₁ U
  have h₅ := B.plain_le hs B.hF zero_le_one
    (show T.mean k.val ξ (fun ω => B.F ω ^ 2) ≤ (1:ℝ)^2 by
      rw [one_pow]; exact Slice.mean_sq_one B.hF B.bounded hs.mass) U
  rw [h₃]
  refine (Schatten.norm_add_le (by norm_num) _ _).trans ?_
  rw [Schatten.norm_smul (p := 4) (by norm_num),abs_neg]
  exact (add_le_add h₄ (mul_le_mul h₂ h₅ (norm_nonneg _ _) (Real.sqrt_nonneg _))).trans_eq (by unfold energy; ring)

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
