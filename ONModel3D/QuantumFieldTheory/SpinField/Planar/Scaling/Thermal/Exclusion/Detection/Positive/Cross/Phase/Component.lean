module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Remote

/-! Read the two real components of an annular phase on a magnetic
window, with a common angular normalization and values in [0,1]. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical Uniqueness
open scoped Topology
open Wall (Observable)
open Wall.Separation
open Wall.Separation.Distance (Ball)

def part : Bool → ℂ →L[ℝ] ℝ
  | false => Complex.reCLM
  | true => Complex.imCLM

theorem part_le (e : Bool) (z : ℂ) : |part e z| ≤ ‖z‖ := by
  cases e
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

variable {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {t : ℝ} (h : Realizes ν S p u Q)

def component (j : ι → ℕ) (e : Bool) (g : Annulus t) (i : ι) : Observable :=
  ⟨fun σ => (1 + part e (Window.exponential g.val (Restriction.vector h t (j i) σ))) / 2,
   (continuous_const.add ((part e).continuous.comp ((Window.exponential g.val).continuous.comp
     (Restriction.vector_continuous ..)))).div_const _⟩

theorem component_bound (e : Bool) (g : Annulus t) (i : ι) (σ : SpinConfiguration 2) :
    component h j e g i σ ∈ Set.Icc (0:ℝ) 1 := by
  have hl := part_le e (Window.exponential g.val (Restriction.vector h t (j i) σ))
  have hn : ‖Window.exponential g.val (Restriction.vector h t (j i) σ)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  rw [hn,abs_le] at hl
  simp only [component,ContinuousMap.coe_mk,Set.mem_Icc]
  constructor <;> linarith only [hl.1,hl.2]

theorem component_test (hj : Tendsto j l atTop) (ht : 0 < t) (e : Bool) (g : Annulus t) :
    Test l (u ∘ j) (t * 3) (component h j e g) := by
  have hn : Tendsto (fun i => (u (j i) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (h.strict.tendsto_atTop.comp hj)
  filter_upwards [(hn.const_mul_atTop ht).eventually_ge_atTop 1] with i hi
  refine ⟨(component h j e g i).continuous.measurable,?_,component_bound h e g i⟩
  intro σ τ hστ
  have hv (x : Site) (hx : x ∈ sites t (u (j i))) : σ x = τ x := by
    apply hστ
    apply mem_box_norm.mpr
    have ha := Nat.lt_floor_add_one (t * 3 * (u (j i):ℝ))
    simp only [Function.comp_apply] at ⊢
    linarith only [ha,hi,(mem_sites.mp hx).2]
  have he : Restriction.vector h t (j i) σ = Restriction.vector h t (j i) τ :=
    congrArg (Critical.assemble (N := 2)) (funext fun a =>
      (Restriction.column_single h t (j i) a).2 σ τ fun x hx => by rw [hv x hx])
  simp only [component,ContinuousMap.coe_mk,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase
end
