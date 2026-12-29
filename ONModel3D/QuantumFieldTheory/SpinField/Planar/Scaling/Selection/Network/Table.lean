module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Table
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Ring

/-! Bounded measurable real tables with the pointwise supremum norm.
Changing width multiplies each entry by a bounded measurable exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table

open BoundedContinuousFunction Filter MeasureTheory
open scoped Topology

/-- The discrete topology is used only to realize the supremum norm.
Measurability is tested on the given measurable space of labels. -/
def Label (Ω : Type*) := Ω

def Label.of {Ω : Type*} (ω : Ω) : Label Ω := ω

def Label.val {Ω : Type*} (ω : Label Ω) : Ω := ω

instance (Ω : Type*) : TopologicalSpace (Label Ω) := ⊥
instance (Ω : Type*) : DiscreteTopology (Label Ω) := ⟨rfl⟩

def borel (Ω : Type*) [MeasurableSpace Ω] : Submodule ℝ (Label Ω →ᵇ ℝ) where
  carrier := {f | Measurable (fun ω : Ω => f (Label.of ω))}
  zero_mem' := measurable_const
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' _ _ h := measurable_const.mul h

/-- Bounded measurable tables, with no quotient by a measure. -/
abbrev Map (Ω : Type*) [MeasurableSpace Ω] := ↥(borel Ω)

variable {Ω : Type*} [MeasurableSpace Ω]

instance : NormedAddCommGroup (Map Ω) := (borel Ω).normedAddCommGroup

instance : SeminormedAddCommGroup (Map Ω) :=
  (borel Ω).normedAddCommGroup.toSeminormedAddCommGroup

instance : NormedSpace ℝ (Map Ω) := (borel Ω).normedSpace

instance : CoeFun (Map Ω) (fun _ => Ω → ℝ) :=
  ⟨fun f ω => f.val (Label.of ω)⟩

theorem measurable (f : Map Ω) : Measurable f := f.property

theorem closed (Ω : Type*) [MeasurableSpace Ω] :
    IsClosed (borel Ω : Set (Label Ω →ᵇ ℝ)) := by
  refine IsSeqClosed.isClosed fun f z hf hz => ?_
  change Measurable (fun ω : Ω => z (Label.of ω))
  refine measurable_of_tendsto_metrizable (fun n => hf n) (tendsto_pi_nhds.mpr fun ω => ?_)
  let E : (Label Ω →ᵇ ℝ) →L[ℝ] ℝ := evalCLM ℝ (Label.of ω)
  exact (E.continuous.tendsto z).comp hz

instance : CompleteSpace (Map Ω) := (closed Ω).completeSpace_coe

/-- Turn pointwise bounds and measurability into a table. -/
def ofBound (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ ω, ‖f ω‖ ≤ C) : Map Ω :=
  ⟨ofNormedAddCommGroupDiscrete (fun ω : Label Ω => f ω.val) C (fun ω => h ω.val),hf⟩

@[simp] theorem ofBound_apply (f : Ω → ℝ) (hf : Measurable f) (C : ℝ)
    (h : ∀ ω, ‖f ω‖ ≤ C) (ω : Ω) : ofBound f hf C h ω = f ω := rfl

@[ext] theorem ext {x y : Map Ω} (h : ∀ ω, x ω = y ω) : x = y := by
  apply Subtype.ext
  exact BoundedContinuousFunction.ext fun ω => h ω.val

def eval (ω : Ω) : Map Ω →L[ℝ] ℝ :=
  (evalCLM ℝ (Label.of ω)).comp (borel Ω).subtypeL

@[simp] theorem eval_apply (ω : Ω) (f : Map Ω) : eval ω f = f ω := rfl

theorem norm_eval_le (x : Map Ω) (ω : Ω) : ‖x ω‖ ≤ ‖x‖ :=
  x.val.norm_coe_le_norm (Label.of ω)

theorem eval_contract (ω : Ω) : ‖eval ω‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [eval_apply,one_mul]
  exact norm_eval_le f ω

theorem norm_le {x : Map Ω} {C : ℝ} (hC : 0 ≤ C) : ‖x‖ ≤ C ↔ ∀ ω, ‖x ω‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).trans ⟨fun h ω => h (Label.of ω),fun h ω => h ω.val⟩

variable (Λ : Ω → ℝ) (hΛ : ∀ ω, 0 ≤ Λ ω) (hm : Measurable Λ)

/-- The graph cutoff on measurable tables is inherited from the bounded table space. -/
def space : Meet.Weight.Space Ω (Map Ω) ℝ := by
  let W := Meet.Weight.table ℝ (fun ω : Label Ω => Λ ω.val) (fun ω => hΛ ω.val)
  let T (r : ℝ) := (W.mask r).comp (borel Ω).subtypeL
  have hT (r : ℝ) (x : Map Ω) (ω : Ω) :
      T r x (Label.of ω) = if Λ ω ≤ r then x ω else 0 := W.project r (Label.of ω) x.val
  refine ⟨Λ,hΛ,eval,eval_contract,fun x r hr hx => (norm_le hr).mpr hx,
    fun r => (T r).codRestrict (borel Ω) (fun x => ?_),?_⟩
  · change Measurable (fun ω : Ω => T r x (Label.of ω))
    simp only [hT]
    exact Measurable.ite (measurableSet_le hm measurable_const) (measurable x) measurable_const
  intro r ω x
  exact hT r x ω

/-- Transport a table to a wider width, with the identity extension to a smaller width. -/
def relax (u v : ℝ) : Map Ω →L[ℝ] Map Ω := by
  let L := Meet.Weight.relax ℝ (fun ω : Label Ω => Λ ω.val) (fun ω => hΛ ω.val)
    (max 0 (v-u)) (le_max_left _ _)
  refine (L.comp (borel Ω).subtypeL).codRestrict (borel Ω) fun x => ?_
  change Measurable (fun ω : Ω => L x.val (Label.of ω))
  dsimp only [L,Meet.Weight.relax]
  simp only [Meet.Weight.multiply_apply,smul_eq_mul]
  exact (Real.continuous_exp.measurable.comp (measurable_const.mul hm)).mul (measurable x)

theorem relax_apply (u v : ℝ) (x : Map Ω) (ω : Ω) :
    relax Λ hΛ hm u v x ω = Real.exp (-(max 0 (v-u)) * Λ ω) * x ω := by
  change Meet.Weight.relax ℝ (fun a : Label Ω => Λ a.val) (fun a => hΛ a.val)
    (max 0 (v-u)) (le_max_left _ _) x.val (Label.of ω) = _
  simp only [Meet.Weight.relax,Meet.Weight.multiply_apply,smul_eq_mul]
  rfl

theorem relax_apply_of_le {u v : ℝ} (h : u ≤ v) (x : Map Ω) (ω : Ω) :
    relax Λ hΛ hm u v x ω = Real.exp (-(v-u) * Λ ω) * x ω := by
  rw [relax_apply,max_eq_right (sub_nonneg.mpr h)]

theorem contract (u v : ℝ) : ‖relax Λ hΛ hm u v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (norm_le (norm_nonneg x)).mpr
  intro ω
  rw [relax_apply,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have h : Real.exp (-(max 0 (v-u)) * Λ ω) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_left _ _)) (hΛ ω))
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (norm_eval_le x ω)

theorem relax_of_ge {u v : ℝ} (h : v ≤ u) :
    relax Λ hΛ hm u v = ContinuousLinearMap.id ℝ (Map Ω) := by
  ext x ω
  rw [relax_apply,max_eq_left (sub_nonpos.mpr h)]
  simp

theorem relax_self (u : ℝ) : relax Λ hΛ hm u u = ContinuousLinearMap.id ℝ (Map Ω) :=
  relax_of_ge Λ hΛ hm le_rfl

theorem relax_comp {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    (relax Λ hΛ hm v w).comp (relax Λ hΛ hm u v) = relax Λ hΛ hm u w := by
  ext x ω
  simp only [ContinuousLinearMap.comp_apply,relax_apply_of_le Λ hΛ hm huv,
    relax_apply_of_le Λ hΛ hm hvw,relax_apply_of_le Λ hΛ hm (huv.trans hvw),← mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- A single factor of the graph size costs at most the reciprocal width. -/
theorem one_loss {δ K : ℝ} {x : Map Ω} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hx : ∀ ω, |x ω| ≤ K * Real.exp (-δ * Λ ω) * Λ ω) : ‖x‖ ≤ K/δ := by
  apply (norm_le (div_nonneg hK hδ.le)).mpr
  intro ω
  rw [Real.norm_eq_abs]
  refine (hx ω).trans ?_
  have he : (δ * Λ ω) * Real.exp (-(δ * Λ ω)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ = (K/δ) * ((δ * Λ ω) * Real.exp (-(δ * Λ ω))) := by
      rw [neg_mul]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (div_nonneg hK hδ.le) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table
end
