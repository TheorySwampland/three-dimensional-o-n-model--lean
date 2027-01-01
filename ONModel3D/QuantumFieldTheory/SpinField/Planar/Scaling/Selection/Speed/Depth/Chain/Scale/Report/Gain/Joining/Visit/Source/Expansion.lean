module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cylinder

/-! Expand a signed sum of tests before integration on both the field and the kernel side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

open MeasureTheory Filter QFTInfra.Foundation
open Critical (RealTest componentTest)
open Critical.Interaction (Kernel)
open scoped Topology Classical

variable {K : Kernel 2} {μ : FieldLaw 2} {n : ℕ}

open Finset

def contrast (f : Fin n → SpinTest 2) (e : Fin n → Bool) :=
  ∑ i, polarity (e i) • f i

private theorem terms (f : Fin n → SpinTest 2) (e : Fin n → Bool)
    (L : Fin n → (SpinTest 2 →ₗ[ℝ] ℝ)) :
    (∏ i, L i (contrast f e)) =
      ∑ a : Fin n → Fin n, phase (e ∘ a) * ∏ i, L i (f (a i)) := by
  simp only [contrast,map_sum,map_smul,smul_eq_mul]
  rw [Fintype.prod_sum (fun (i : Fin n) j => polarity (e j) * L i (f j))]
  exact sum_congr rfl fun a _ => prod_mul_distrib

theorem power_contrast {G : Reference.Source} (h : Reference.Generates G μ)
    (f : Fin n → SpinTest 2) (e : Fin n → Bool) :
    (∫ ω, (ω (contrast f e))^n ∂μ.toMeasure) =
      ∑ a : Fin n → Fin n, phase (e ∘ a) * mixedMoment μ (f ∘ a) := by
  have he (ω : Field 2) : (ω (contrast f e))^n =
      ∑ a : Fin n → Fin n, phase (e ∘ a) * ∏ i, ω (f (a i)) := by
    simpa only [Fin.prod_const,ContinuousLinearMap.coe_coe] using
      terms f e (fun _ => ω.toLinearMap)
  simp only [he]
  refine (integral_finsetSum univ (fun a _ => (products h n (f ∘ a)).const_mul
    (phase (e ∘ a)))).trans ?_
  exact sum_congr rfl fun a _ => integral_const_mul _ _

private def evaluate (x : Point 2) (j : Fin 2) : SpinTest 2 →ₗ[ℝ] ℝ where
  toFun f := f x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagonal_contrast (f : Fin n → SpinTest 2) (e : Fin n → Bool)
    (h : ∀ a : Fin n → Fin n, ∀ c, Integrable (density K (f ∘ a) c)) :
    diagonal K (contrast f e) n =
      ∑ a : Fin n → Fin n, phase (e ∘ a) * mixed K (f ∘ a) := by
  have he (c : Fin n → Fin 2) (x : Config 2 n) :
      density K (fun _ => contrast f e) c x =
        ∑ a : Fin n → Fin n, phase (e ∘ a) * density K (f ∘ a) c x := by
    change K n c x * (∏ i, evaluate (x i) (c i) (contrast f e)) = _
    rw [terms,mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  simp only [diagonal,mixed,he,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (fun a _ => (h a c).const_mul (phase (e ∘ a)))]
  exact sum_congr rfl fun a _ => integral_const_mul _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
end
