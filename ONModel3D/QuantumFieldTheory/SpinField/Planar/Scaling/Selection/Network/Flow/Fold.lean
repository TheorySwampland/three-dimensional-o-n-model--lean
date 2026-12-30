module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Rung
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.PeriodData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Compress the ladder coefficients to the symmetric templates. Removing
half the compensation gives the update functional of the restricted channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

namespace Frame

variable {κ ι : Type} [Fintype κ] [Fintype ι]

/-- The entries of a finite linear map in the indexing convention of the table. -/
def array (L : (κ → ℝ) →L[ℝ] ι → ℝ) (q : ι × κ) : ℝ := entry q.1 q.2 L

theorem entry_compress (P : (κ → ℝ) →L[ℝ] ι → ℝ) (S : (ι → ℝ) →L[ℝ] κ → ℝ)
    (L : (κ → ℝ) →L[ℝ] κ → ℝ) (i j : ι) :
    entry i j (P.comp (L.comp S)) = ∑ q : κ × κ,
      entry q.1 q.2 L * (array P (i,q.1) * array S (q.2,j)) := by
  rw [entry_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [entry_comp,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {o : F.Tables} {V : Family → ℝ}

theorem folded_form (X : F.Quantity o (ℕ × (κ × κ))) (hX : X.weight = Weight.one)
    (P : (κ → ℝ) →L[ℝ] ι → ℝ) (S : (ι → ℝ) →L[ℝ] κ → ℝ)
    (L : ℕ → (κ → ℝ) →L[ℝ] κ → ℝ)
    (hL : ∀ n i j, X.form V (n,i,j) = F.rung (n+1) * entry i j (L n))
    (n : ℕ) (i j : ι) :
    (F.folded X hX (array P) (array S)).form V (n,i,j) =
      F.rung (n+1) * entry i j (P.comp ((L n).comp S)) := by
  rw [entry_compress,Finset.mul_sum]
  change (∑ q : κ × κ, X.form V (n,q.1,q.2) * (array P (i,q.1) * array S (q.2,j))) = _
  exact Finset.sum_congr rfl fun q _ => by rw [hL,mul_assoc]

theorem functional_sum (r : ℕ) (U : Table.Map (ℕ × (ι × ι)))
    (y : Seq (Column (Fin r → ℝ) (ι → ℝ))) :
    HasSum (fun n => (matrix (level n U)).comp (y n)) (functional r U y) := by
  unfold functional
  exact gather_apply (m := fun n => (matrix (κ := ι) (ι := ι)).comp (level n))
    (c := updateBound (κ := ι)) _ _ U y

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem level_entry (X : F.Quantity o (ℕ × (ι × ι))) (hX : X.weight = Weight.one)
    (hV : Steady F.cost F.period_pos o V) (n : ℕ) (i j : ι) :
    entry i j (matrix (level n (bounded (X.form V)))) = (1/2)^n * X.form V (n,i,j) := by
  rw [entry_matrix,level,pullback_apply,X.bounded_form hX hV]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem rung_level (F : Frame κ) (n : ℕ) :
    (1/2)^n * F.rung (n+1) = ((1/2:ℝ)⁻¹)^n * (F.ratio.val^3)^(n+1) := by
  rw [rung,← mul_assoc,← mul_pow,pow_mul]
  norm_num

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem reads (X : F.Quantity o (ℕ × (ι × ι))) (hX : X.weight = Weight.one)
    (hV : Steady F.cost F.period_pos o V)
    (t : H →L[ℝ] H) (f : (ι → ℝ) →L[ℝ] H)
    (g : H →L[ℝ] ι → ℝ) (D : (ι → ℝ) →L[ℝ] ι → ℝ)
    (hc : ∀ n i j, X.form V (n,i,j) =
      F.rung (n+1) * entry i j (Channel.coefficient t f g D n)) (r : ℕ) :
    Reads (1/2) (F.ratio.val^3 • t) f g D (functional r (bounded (X.form V))) := by
  intro y
  refine (functional_sum r _ y).congr_fun fun n => ?_
  rw [← ContinuousLinearMap.smul_comp]
  refine congrArg (fun L : (ι → ℝ) →L[ℝ] ι → ℝ => L.comp (y n)) (matrix_ext fun i j => ?_)
  rw [level_entry X hX hV,hc,← mul_assoc,rung_level,Channel.coefficient_smul,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
