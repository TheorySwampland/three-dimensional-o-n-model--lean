module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Projection
public import ONModel3D.StatisticalMechanics.Recovery
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! The positive affine tests separate all projected records. Use
the continuous-function argument of PhaseDiagram.XY.Determination
on the compact product of discs, with every finite list of slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge (Disc Residual spinProj)

variable {N : ℕ+} {i j : Fin N}

variable {k : ℕ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem productTest_cons (a : Slot i j) (s : Bool) (p : Fin k → Slot i j) (b : Fin k → Bool) :
    productTest (Fin.cons a p) (Fin.cons s b) = factor a s * productTest p b := by
  rw [productTest,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,productTest]

theorem factor_separates {u v : Record i j} (hne : u ≠ v) :
    ∃ a : Slot i j, factor a true u ≠ factor a true v := by
  by_contra! h
  apply hne
  funext x
  apply Subtype.ext
  apply PiLp.ext
  intro q
  have he := h (x,q)
  change 1 + 1/2 * (u x).val q = 1 + 1/2 * (v x).val q at he
  linarith

private theorem vanish_adjoin {L : C(Record i j,ℝ) →L[ℝ] ℝ}
    (h : ∀ (k : ℕ) (p : Fin k → Slot i j) (b : Fin k → Bool), L (productTest p b) = 0)
    {f : C(Record i j,ℝ)} (hf : f ∈ Algebra.adjoin ℝ {F | ∃ a, F = factor a true}) :
    L f = 0 := by
  let Z (g : C(Record i j,ℝ)) :=
    ∀ (k : ℕ) (p : Fin k → Slot i j) (b : Fin k → Bool), L (g * productTest p b) = 0
  have hm : ∀ g, Z g → Z (f*g) := by
    refine Algebra.adjoin_induction (p := fun F _ => ∀ g, Z g → Z (F*g)) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨a,rfl⟩ g hg k p b
      rw [mul_comm (factor a true) g,mul_assoc,← productTest_cons,hg]
    · intro r g hg k p b
      rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_mul_assoc,map_smul,hg,
        smul_zero]
    · intro a b _ _ ha hb g hg k p s
      rw [add_mul,add_mul,map_add,ha g hg,hb g hg,zero_add]
    · intro a b _ _ ha hb g hg
      rw [mul_assoc]
      exact ha _ (hb g hg)
  have h1 : Z 1 := fun _ p b => by rw [one_mul,h]
  simpa [productTest] using hm 1 h1 0 Fin.elim0 Fin.elim0

theorem ext_of_products {L : C(Record i j,ℝ) →L[ℝ] ℝ}
    (h : ∀ (k : ℕ) (p : Fin k → Slot i j) (b : Fin k → Bool), L (productTest p b) = 0) :
    L = 0 := by
  let B := Algebra.adjoin ℝ {F : C(Record i j,ℝ) | ∃ a, F = factor a true}
  have hb : B.SeparatesPoints := by
    intro u v huv
    obtain ⟨a,ha⟩ := factor_separates huv
    have hmem : factor a true ∈ B := Algebra.subset_adjoin ⟨a,rfl⟩
    exact ⟨_,⟨_,hmem,rfl⟩,ha⟩
  have hz : closure (B : Set C(Record i j,ℝ)) ⊆ {f | L f = 0} :=
    closure_minimal (fun _ hf => vanish_adjoin h hf) (isClosed_eq L.continuous continuous_const)
  apply ContinuousLinearMap.ext
  intro f
  exact hz (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hb f)

theorem map_pr_eq (h : ∀ (k : ℕ) (p : Fin k → Slot i j) (b : Fin k → Bool),
    (∫ σ, window p b σ ∂μ.toMeasure) = ∫ σ, window p b σ ∂ν.toMeasure) :
    μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j) := by
  let r : C(SpinConfiguration N,Record i j) := ⟨_,continuous_pr i j⟩
  let L := (testIntegral μ.toMeasure - testIntegral ν.toMeasure).comp
    (ContinuousMap.compCLM ℝ ℝ r)
  have hL : L = 0 := ext_of_products fun k p b => sub_eq_zero.mpr (h k p b)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (measurable_pr i j).aemeasurable F.continuous.aestronglyMeasurable,
    integral_map (measurable_pr i j).aemeasurable F.continuous.aestronglyMeasurable]
  exact sub_eq_zero.mp (show L F.toContinuousMap = 0 by rw [hL]; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
