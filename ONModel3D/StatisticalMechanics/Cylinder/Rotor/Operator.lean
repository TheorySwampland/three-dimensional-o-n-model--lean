module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Result
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Coordinates of finite-dimensional operators. Taking derivatives
column by column suffices for derivatives in operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

abbrev Op (d : ℕ+) := Carrier d →L[ℂ] Carrier d

def basis (d : ℕ+) : Module.Basis (Fin d) ℂ (Carrier d) :=
  (EuclideanSpace.basisFun (Fin d) ℂ).toBasis

def assemble (d : ℕ+) : (Fin d → Carrier d) →L[ℝ] Op d :=
  (((basis d).constr ℂ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
    |>.toContinuousLinearMap.restrictScalars ℝ

theorem assemble_apply (A : Op d) : assemble d (fun i => A (basis d i)) = A := by
  have he : (basis d).constr ℂ (fun i => A (basis d i)) = A.toLinearMap := by
    apply (basis d).ext
    intro i
    rw [Module.Basis.constr_basis]
    rfl
  exact congrArg (fun T : Module.End ℂ (Carrier d) => LinearMap.toContinuousLinearMap T) he

theorem derivative {A : ℝ → Op d} {B : Op d} {t : ℝ}
    (h : ∀ v, HasDerivAt (fun s => A s v) (B v) t) : HasDerivAt A B t := by
  have hp : HasDerivAt (fun s i => A s (basis d i)) (fun i => B (basis d i)) t :=
    hasDerivAt_pi.mpr fun _ => h _
  have he := (assemble d).hasFDerivAt.comp_hasDerivAt t hp
  rw [assemble_apply] at he
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun x => (assemble_apply (A x)).symm)

def act (R : Action N d) (g : GroupO N) : Op d := (R g).toContinuousLinearMap

theorem act_apply (R : Action N d) (g : GroupO N) (v : Carrier d) :
    act R g v = R g v := rfl

theorem act_mul (R : Action N d) (g h : GroupO N) :
    act R (g*h) = act R g * act R h := by
  rw [act, map_mul]
  rfl

theorem act_one (R : Action N d) : act R 1 = 1 := by rw [act, map_one]; rfl

theorem act_norm (hR : IsType R) (g : GroupO N) : ‖act R g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [act_apply, hR.2.2, one_mul]

theorem continuous_act (hR : IsType R) : Continuous (act R) := by
  have hc : Continuous (fun g i => act R g (basis d i)) :=
    continuous_pi fun _ => hR.2.1 _
  exact ((assemble d).continuous.comp hc).congr fun g => assemble_apply _

theorem integral_right {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → Op d} (hf : Integrable f μ) (T : Op d) :
    (∫ x, f x * T ∂μ) = (∫ x, f x ∂μ) * T :=
  ((ContinuousLinearMap.compL ℂ (Carrier d) (Carrier d) (Carrier d)).flip T).integral_comp_comm hf

theorem integral_left {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → Op d} (hf : Integrable f μ) (T : Op d) :
    (∫ x, T * f x ∂μ) = T * ∫ x, f x ∂μ :=
  ((ContinuousLinearMap.compL ℂ (Carrier d) (Carrier d) (Carrier d)) T).integral_comp_comm hf

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
