module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Resolvent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Unweight the finite ladder matrices as a convergent series of bilateral shifts. This is a continuous linear operation on the whole coefficient table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Line

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (F : Frame κ) {γ : ℝ}

abbrev ListTable (κ : Type) [MeasurableSpace κ] := Table.Map (ℕ × (κ × κ))
abbrev Block (κ : Type) [Fintype κ] := (κ → ℝ) →L[ℝ] κ → ℝ
abbrev Transfer (κ : Type) [Fintype κ] := Line (κ → ℝ) →L[ℝ] Line (κ → ℝ)

/-- Undo the ladder compensation and impose the radius of the spectral window. -/
def discount (γ : ℝ) (n : ℕ) := γ^(n+1) / F.rung (n+1)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem discount_le (hγ : 0 ≤ γ) (hl : γ ≤ F.ratio.val^3) (n : ℕ) :
    |discount F γ n| ≤ (1/4)^n := by
  have hB : 0 < F.ratio.val := F.ratio.property
  have he : discount F γ n = (γ / F.ratio.val^3)^(n+1) * (1/4)^n := by
    rw [discount,Frame.rung,pow_mul,div_pow,one_div,inv_pow,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring
  rw [he,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by positivity) ((div_le_one (by positivity : 0 < F.ratio.val^3)).mpr hl))

/-- One matrix of the bounded coefficient table. -/
def atLevel (n : ℕ) : ListTable κ →L[ℝ] Block κ :=
  matrix.comp (pullback (fun q => (n,q)) .of_discrete (fun _ => 1) measurable_const
    zero_le_one (fun _ => (abs_one (α := ℝ)).le))

theorem atLevel_entry (v : ListTable κ) (n : ℕ) (i j : κ) :
    entry i j (atLevel n v) = v (n,i,j) := by
  rw [atLevel,ContinuousLinearMap.comp_apply,entry_matrix,pullback_apply,one_mul]

theorem atLevel_le (n : ℕ) :
    ‖(atLevel n : ListTable κ →L[ℝ] Block κ)‖ ≤ ‖(matrix : Table.Map (κ × κ) →L[ℝ] Block κ)‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (pullback_norm _ _ _ _ _ _)

def term (γ : ℝ) (n : ℕ) : ListTable κ →L[ℝ] Transfer κ :=
  discount F γ n • (move ((n:ℤ)+1)).comp (atLevel (n+1))

private theorem scaled_norm {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Y →L[ℝ] V) (T : X →L[ℝ] Y) {C c d : ℝ}
    (hl : ‖L‖ ≤ 1) (ht : ‖T‖ ≤ C) (hc : |c| ≤ d) :
    ‖c • L.comp T‖ ≤ d * C := by
  rw [norm_smul,Real.norm_eq_abs]
  refine mul_le_mul hc ?_ (norm_nonneg _) ((abs_nonneg _).trans hc)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans ht

set_option maxHeartbeats 800000 in
private theorem term_le (hγ : 0 ≤ γ) (hl : γ ≤ F.ratio.val^3) (n : ℕ) :
    ‖term F γ n‖ ≤ (1/4)^n * ‖(matrix : Table.Map (κ × κ) →L[ℝ] Block κ)‖ := by
  have hm : ‖(move ((n:ℤ)+1) : Block κ →L[ℝ] Transfer κ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact move_norm _ _
  unfold term
  exact scaled_norm (X := ListTable κ) (Y := Block κ) (V := Transfer κ)
    (move ((n:ℤ)+1)) (atLevel (n+1)) hm (atLevel_le _) (discount_le F hγ hl n)

private theorem geometric {E : Type} [NormedAddCommGroup E] [CompleteSpace E] (f : ℕ → E)
    {C : ℝ} (h : ∀ n, ‖f n‖ ≤ (1/4)^n * C) : Summable f :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right C) h

theorem term_summable (hγ : 0 ≤ γ) (hl : γ ≤ F.ratio.val^3) :
    Summable (term F γ) :=
  geometric (term F γ) (term_le F hγ hl)

/-- The inverse in the local response is applied to this operator. -/
def denominator (γ : ℝ) : ListTable κ →L[ℝ] Transfer κ :=
  (move 0).comp (atLevel 0) - ∑' n, term F γ n

theorem denominator_eq (hγ : 0 ≤ γ) (hl : γ ≤ F.ratio.val^3) (v : ListTable κ)
    {C : Block κ} {A : ℕ → Block κ} (hC : atLevel 0 v = C)
    (hA : ∀ n, atLevel (n+1) v = F.rung (n+1) • A n) :
    denominator F γ v = move 0 C - series γ A := by
  have hs := (ContinuousLinearMap.apply ℝ (Transfer κ) v).hasSum (term_summable F hγ hl).hasSum
  rw [denominator,_root_.sub_apply,ContinuousLinearMap.comp_apply,hC,series]
  refine congrArg (move 0 C - ·) (HasSum.tsum_eq (hs.congr_fun fun n => ?_)).symm
  have hB : 0 < F.ratio.val := F.ratio.property
  have hr : F.rung (n+1) ≠ 0 := by rw [Frame.rung]; positivity
  change _ = term F γ n v
  rw [term,_root_.smul_apply,ContinuousLinearMap.comp_apply,hA,← map_smul,smul_smul,
    discount,div_mul_cancel₀ _ hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
