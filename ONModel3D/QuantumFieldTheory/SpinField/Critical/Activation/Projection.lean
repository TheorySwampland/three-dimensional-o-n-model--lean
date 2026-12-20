module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Disc

/-! Projected records and the positive affine factors of
os/vector/activate.md. A slot can repeat a site or a coordinate.
Only coordinate directions are needed to determine the projected law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge (Disc Residual spinProj)

variable {N : ℕ+} {i j : Fin N}

abbrev Record (i j : Fin N) := Site → Disc i j

def pr (i j : Fin N) (σ : SpinConfiguration N) : Record i j :=
  fun x => spinProj i j (σ x)

theorem continuous_pr (i j : Fin N) : Continuous (pr i j) :=
  continuous_pi fun x => (Charge.continuous_spinProj i j).comp (continuous_apply x)

theorem measurable_pr (i j : Fin N) : Measurable (pr i j) :=
  (continuous_pr i j).measurable

abbrev Slot (i j : Fin N) := Site × Residual i j

def slope (b : Bool) : ℝ := if b then 1/2 else -(1/2)

theorem abs_slope (b : Bool) : |slope b| = 1/2 := by
  cases b <;> norm_num [slope]

def factor (p : Slot i j) (b : Bool) : C(Record i j,ℝ) :=
  ⟨fun u => 1 + slope b * (u p.1).val p.2,continuous_const.add
    (continuous_const.mul ((EuclideanSpace.proj p.2).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply p.1))))⟩

theorem factor_bounds (p : Slot i j) (b : Bool) (u : Record i j) :
    1/2 ≤ factor p b u ∧ factor p b u ≤ 3/2 := by
  have ha : |(u p.1).val p.2| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (u p.1).val p.2).trans
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using (u p.1).property)
  have h : |slope b * (u p.1).val p.2| ≤ 1/2 := by
    rw [abs_mul,abs_slope]
    linarith
  change 1/2 ≤ 1 + slope b * (u p.1).val p.2 ∧ 1 + slope b * (u p.1).val p.2 ≤ 3/2
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

theorem sum_factor (p : Slot i j) (u : Record i j) :
    ∑ b, factor p b u = 2 := by
  rw [Fintype.sum_bool]
  simp only [factor,ContinuousMap.coe_mk,slope,ite_true,Bool.false_eq_true,ite_false]
  ring

variable {k : ℕ}

def productTest (p : Fin k → Slot i j) (b : Fin k → Bool) : C(Record i j,ℝ) :=
  ∏ a, factor (p a) (b a)

theorem productTest_apply (p : Fin k → Slot i j) (b : Fin k → Bool) (u : Record i j) :
    productTest p b u = ∏ a, (1 + slope (b a) * (u (p a).1).val (p a).2) := by
  rw [productTest,ContinuousMap.prod_apply]
  rfl

theorem productTest_bounds (p : Fin k → Slot i j) (b : Fin k → Bool) (u : Record i j) :
    (1/2 : ℝ)^k ≤ productTest p b u ∧ productTest p b u ≤ (3/2 : ℝ)^k := by
  rw [productTest,ContinuousMap.prod_apply]
  have hf (a : Fin k) := factor_bounds (p a) (b a) u
  constructor
  · simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => by norm_num : ∀ _ ∈ (Finset.univ : Finset (Fin k)), (0:ℝ) ≤ 1/2)
      (fun a _ => (hf a).1)
  · simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun a _ => (by norm_num : (0:ℝ) ≤ 1/2).trans (hf a).1)
      (fun a _ => (hf a).2)

theorem sum_productTest (p : Fin k → Slot i j) (u : Record i j) :
    ∑ b : Fin k → Bool, productTest p b u = 2^k := by
  simp only [productTest,ContinuousMap.prod_apply]
  rw [← Fintype.prod_sum (fun a b => factor (p a) b u)]
  simp only [sum_factor,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def window (p : Fin k → Slot i j) (b : Fin k → Bool) : C(SpinConfiguration N,ℝ) :=
  (productTest p b).comp ⟨pr i j,continuous_pr i j⟩

theorem window_apply (p : Fin k → Slot i j) (b : Fin k → Bool) (σ : SpinConfiguration N) :
    window p b σ = ∏ a, (1 + slope (b a) * (σ (p a).1).val (p a).2.val) :=
  productTest_apply p b (pr i j σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
