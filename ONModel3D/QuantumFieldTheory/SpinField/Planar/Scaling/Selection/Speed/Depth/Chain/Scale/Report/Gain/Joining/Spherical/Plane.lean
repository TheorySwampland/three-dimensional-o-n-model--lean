module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local

/-! Time reflection for smooth positive half-space windows implies the Gram inequality for arbitrary finite moment tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Multiple.Expansion.Window
open Reference.Reflection (FinitePositive read measurable_read)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped ComplexConjugate

def mirror : RealTest → RealTest := (coordinateFieldMirror 0).reflectTest

def Half (f : RealTest) : Prop := HasCompactSupport ⇑f ∧ ∀ x ∈ tsupport ⇑f, 0 < x 0

def PlanePositive (Q : FieldLaw 2) : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → Fin 2) (f : I → RealTest), (∀ i, Half (f i)) →
    FinitePositive Q (fun i => componentTest (a i) (f i))
      (fun i => componentTest (a i) (mirror (f i)))

variable {ι : Type} [Fintype ι] {A : Table ι}

theorem plane_table (hm : Collision.HasProducts Q) (hp : PlanePositive Q)
    (ha : ∀ i j, Half ((A.term i).f j)) :
    0 ≤ ∫ ω, (A.map mirror).value ω * A.value ω ∂Q.toMeasure := by
  let J := Σ i, Fin (A.term i).n
  let a : J → Fin 2 := fun z => (A.term z.1).l z.2
  let f : J → RealTest := fun z => (A.term z.1).f z.2
  let u (z : J) := componentTest (N := 2) (a z) (f z)
  let v (z : J) := componentTest (N := 2) (a z) (mirror (f z))
  have h : FinitePositive Q u v := hp J a f (fun z => ha _ _)
  let F (z : J → ℝ) := ((∑ i, A.coeff i * ∏ j : Fin (A.term i).n, z ⟨i,j⟩ : ℝ) : ℂ)
  have hc : Continuous F := by
    unfold F
    fun_prop
  have hx : MemLp F 2 (Q.toMeasure.map (read u)) := by
    rw [memLp_map_measure_iff hc.aestronglyMeasurable (measurable_read u).aemeasurable]
    refine (memLp_two_iff_integrable_sq_norm
      (hc.measurable.comp (measurable_read u)).aestronglyMeasurable).mpr ?_
    change Integrable (fun ω => ‖(A.value ω : ℂ)‖^2) Q.toMeasure
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Table.square_integrable hm A
  have he := (h.extend F hx).2
  change 0 ≤ (∫ ω, conj (((A.map mirror).value ω : ℝ) : ℂ) *
    (A.value ω : ℂ) ∂Q.toMeasure).re at he
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,
    Complex.ofReal_re] at he
  exact he

theorem plane_gram (hm : Collision.HasProducts Q) (hp : PlanePositive Q)
    (ha : ∀ i j, Half ((A.term i).f j)) :
    0 ≤ ∑ i, ∑ j, A.coeff i * A.coeff j *
      mixedMoment Q (((A.term i).map mirror).join (A.term j)).tests := by
  have he := plane_table hm hp (A := A) ha
  rw [← Table.ordinary_pair hm] at he
  simp only [Table.ordinary,sum_inner] at he
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,
    Window.inner_raw,Table.map,← mul_assoc] at he
  refine he.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm (A.coeff j)]

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
