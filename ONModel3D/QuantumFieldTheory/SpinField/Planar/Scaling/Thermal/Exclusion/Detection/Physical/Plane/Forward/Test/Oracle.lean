module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Flag

/-! Finite forecasts of a remote angular record. A common error
bound applies to all joint tests of the local spins and report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

variable {S T : Type} [Fintype S] [Fintype T] {A K Y : Set Site}
    {Z : S → Reading} {R F : S → T → Reading} {V : Reading}
    {g : Patch.Spin → T} {d c M : ℝ}

def Split (Z : S → Reading) : Prop :=
  (∀ s, Valid (Z s)) ∧ ∀ σ, ∑ s, Z s σ = 1

def discrepancy (g : Patch.Spin → T) (Z : S → Reading)
    (R F : S → T → Reading) (σ : Patch.Spin) :=
  ∑ s, Z s σ * (F s (g σ) σ - ∑ i, F s i σ * R s i σ)

def Oracle (A K Y : Set Site) (Z : S → Reading) (d : ℝ) : Prop :=
  ∀ {T : Type} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (g : Patch.Spin → T), Measurable g → DependsOn g Y →
    ∃ R : S → T → Reading, (∀ s, Split (R s)) ∧ (∀ s i, DependsOn (R s i) K) ∧
      ∀ F : S → T → Reading, (∀ s i, Measurable (F s i)) →
        (∀ s i, DependsOn (F s i) A) → (∀ s i σ, |F s i σ| ≤ 1) →
        |∫ σ, discrepancy g Z R F σ ∂vacuum| ≤ d

theorem Split.bound {x : S → ℝ} (hz : Split Z) (σ : Patch.Spin)
    (hx : ∀ s, |x s| ≤ c) : |∑ s, x s * Z s σ| ≤ c := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ s, c * Z s σ := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [abs_mul,abs_of_nonneg ((hz.1 s).2 σ).1]
      exact mul_le_mul_of_nonneg_right (hx s) ((hz.1 s).2 σ).1
    _ = c := by rw [← Finset.mul_sum,hz.2,mul_one]

theorem discrepancy_bound (hz : Split Z) (hr : ∀ s, Split (R s)) (σ : Patch.Spin)
    (hf : ∀ s i, |F s i σ| ≤ c) : |discrepancy g Z R F σ| ≤ 2*c := by
  unfold discrepancy
  simp_rw [mul_comm (Z _ _)]
  refine hz.bound σ fun s => (abs_sub ..).trans ?_
  rw [two_mul]
  exact add_le_add (hf _ _) ((hr s).bound σ (hf s))

theorem discrepancy_mul (g : Patch.Spin → T) (Z : S → Reading)
    (R F : S → T → Reading) (W : Reading) (σ : Patch.Spin) :
    discrepancy g Z R (fun s i τ => W τ * F s i τ) σ =
      W σ * discrepancy g Z R F σ := by
  unfold discrepancy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm (W _) (Z _ _),mul_sub (W σ),Finset.mul_sum]
  simp only [mul_assoc]

variable [MeasurableSpace T] [MeasurableSingletonClass T]

theorem discrepancy_measurable (hg : Measurable g) (hz : Split Z) (hr : ∀ s, Split (R s))
    (hf : ∀ s i, Measurable (F s i)) : Measurable (discrepancy g Z R F) := by
  refine Finset.measurable_fun_sum _ fun s _ => ?_
  have hm : Measurable (fun p : T × Patch.Spin => F s p.1 p.2) :=
    measurable_from_prod_countable_right (hf s)
  exact (hz.1 s).1.mul ((hm.comp (hg.prodMk measurable_id)).sub
    (Finset.measurable_fun_sum _ fun i _ => (hf s i).mul ((hr s).1 i).1))

theorem discrepancy_int (hg : Measurable g) (hz : Split Z) (hr : ∀ s, Split (R s))
    (hf : ∀ s i, Measurable (F s i)) (hb : ∀ s i σ, |F s i σ| ≤ 1) :
    Integrable (discrepancy g Z R F) vacuum :=
  .of_bound (discrepancy_measurable hg hz hr hf).aestronglyMeasurable (2*1)
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le
      (discrepancy_bound hz hr σ fun _ _ => hb _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
