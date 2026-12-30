module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Solve
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Mul

/-! Finite matrices whose entries are quantities of a table, and the entries
of their inverses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open scoped Topology Ring

variable {I J N : Type*} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace N]
    [DiscreteMeasurableSpace I] [DiscreteMeasurableSpace J] [DiscreteMeasurableSpace N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- The table with one entry. -/
def unitEntry (j : J) : Table.Map J :=
  Table.ofBound (fun i => if i = j then 1 else 0) .of_discrete 1 fun i => by
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]; exact zero_le_one

/-- A vector with finitely many given coordinates. -/
def assemble [Fintype I] (v : I → E) : Table.Map I →L[ℝ] E := ∑ i, (Table.eval i).smulRight (v i)

omit [DiscreteMeasurableSpace I] in
theorem assemble_apply [Fintype I] (v : I → E) (x : Table.Map I) :
    assemble v x = ∑ i, x i • v i := by
  rw [assemble,_root_.sum_apply]
  rfl

/-- The table of finitely many linear functions. -/
def collect [Fintype J] (l : J → E →L[ℝ] ℝ) : E →L[ℝ] Table.Map J :=
  ∑ j, (l j).smulRight (unitEntry j)

theorem collect_apply [Fintype J] (l : J → E →L[ℝ] ℝ) (x : E) (j : J) : collect l x j = l j x := by
  classical
  rw [collect,_root_.sum_apply]
  refine (map_sum (Table.eval j) _ _).trans ?_
  refine (Finset.sum_eq_single j (fun i _ hi => ?_) fun h => (h (Finset.mem_univ j)).elim).trans ?_
  · change l i x * (if j = i then (1:ℝ) else 0) = 0
    rw [ite_eq_right hi.symm,mul_zero]
  · change l j x * (if j = j then (1:ℝ) else 0) = l j x
    rw [ite_eq_left rfl,mul_one]

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

open scoped Classical in
/-- The matrix unit from the coordinate `j` to the coordinate `i`. -/
def cell (i : κ) (j : ι) : (ι → ℝ) →L[ℝ] κ → ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).smulRight (Pi.single i 1)

open scoped Classical in
/-- One entry of a matrix. -/
def entry (i : κ) (j : ι) : ((ι → ℝ) →L[ℝ] κ → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (κ → ℝ) (Pi.single j (1:ℝ)))

omit [Fintype κ] in
open scoped Classical in
theorem entry_apply [Fintype κ] (i : κ) (j : ι) (L : (ι → ℝ) →L[ℝ] κ → ℝ) :
    entry i j L = L (Pi.single j 1) i := rfl

theorem apply_eq_sum (L : (ι → ℝ) →L[ℝ] κ → ℝ) (x : ι → ℝ) (i : κ) :
    L x i = ∑ j, entry i j L * x j := by
  classical
  have h : x = ∑ j, x j • (Pi.single j (1:ℝ) : ι → ℝ) := by
    funext k
    rw [Finset.sum_apply]
    refine ((Finset.sum_eq_single k (fun j _ hj => ?_) fun h => (h (Finset.mem_univ k)).elim).trans ?_).symm
    · rw [Pi.smul_apply,Pi.single_eq_of_ne hj.symm,smul_zero]
    · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  conv_lhs => rw [h]
  rw [map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

open scoped Classical in
theorem entry_cell (i i' : κ) (j j' : ι) :
    entry i j (cell i' j') = if i = i' ∧ j = j' then 1 else 0 := by
  change (Pi.single j (1:ℝ) : ι → ℝ) j' * (Pi.single i' (1:ℝ) : κ → ℝ) i = _
  rw [Pi.single_apply,Pi.single_apply]
  by_cases h₁ : i = i' <;> by_cases h₂ : j = j' <;> simp [h₁,h₂,eq_comm]

/-- Two matrices with the same entries are equal. -/
theorem matrix_ext {L M : (ι → ℝ) →L[ℝ] κ → ℝ} (h : ∀ i j, entry i j L = entry i j M) : L = M := by
  ext1 x
  funext i
  rw [apply_eq_sum,apply_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h]

variable [MeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace κ] [DiscreteMeasurableSpace ι]

/-- The matrix with given entries. -/
def matrix : Table.Map (κ × ι) →L[ℝ] (ι → ℝ) →L[ℝ] κ → ℝ := assemble fun q => cell q.1 q.2

omit [DiscreteMeasurableSpace κ] [DiscreteMeasurableSpace ι] in
theorem entry_matrix (x : Table.Map (κ × ι)) (i : κ) (j : ι) : entry i j (matrix x) = x (i,j) := by
  classical
  rw [matrix,assemble_apply,map_sum]
  refine (Finset.sum_eq_single (i,j) (fun q _ hq => ?_) fun h => (h (Finset.mem_univ _)).elim).trans ?_
  · rw [map_smul,entry_cell,ite_eq_right,smul_zero]
    rintro ⟨rfl,rfl⟩
    exact hq rfl
  · rw [map_smul,entry_cell,ite_eq_left ⟨rfl,rfl⟩,smul_eq_mul,mul_one]

variable {A B b C : ℝ} {hb : 0 < b} {o : Sheet A B b}

/-- The entries of the inverse of a finite matrix of quantities. -/
def Symbol.inverse (S : Symbol C hb o (κ × κ)) (hS : S.weight = Weight.one) {V : Family → ℝ}
    (hV : Steady C hb o V) (h : IsUnit (matrix (bounded (S.form V)))) : Symbol C hb o (κ × κ) :=
  S.apply hS hV (f := fun x => collect (fun q => entry q.1 q.2) (Ring.inverse (matrix x))) (by
    obtain ⟨u,hu⟩ := h
    have h₁ : AnalyticAt ℝ (matrix : Table.Map (κ × κ) →L[ℝ] _) (bounded (S.form V)) :=
      ContinuousLinearMap.analyticAt _ _
    have h₂ : AnalyticAt ℝ Ring.inverse (matrix (bounded (S.form V))) := hu ▸ analyticAt_inverse u
    exact (ContinuousLinearMap.analyticAt _ _).comp (h₂.comp_of_eq h₁ rfl))

theorem Symbol.inverse_form (S : Symbol C hb o (κ × κ)) (hS : S.weight = Weight.one)
    {V : Family → ℝ} (hV : Steady C hb o V) (h : IsUnit (matrix (bounded (S.form V))))
    (W : Family → ℝ) (i j : κ) :
    (S.inverse hS hV h).form W (i,j) = entry i j (matrix (bounded (S.form W)))⁻¹ʳ :=
  collect_apply _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
