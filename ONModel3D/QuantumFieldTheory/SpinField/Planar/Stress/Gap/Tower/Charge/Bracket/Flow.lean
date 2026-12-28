module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh transpose_integrable)
open WardFlux (jac)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

/-! The derivative of a compact density under the flow of a smooth
vector field has zero integral. No growth condition on the field is
needed outside the support. -/

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι : Type} {Y : ι → PointSource n}
    {τ : Fin 3 × Fin 3 → ι} {H : PointSource.Collection ι}
    {m : ℕ} {l : Fin m → ι} {y : Config 2 m} {x : Point 2}
    {V W : Point 2 → Point 2} {f g : Point 2 → ℝ}

def densityDerivative (V : Point 2 → Point 2) (f : Point 2 → ℝ) (x : Point 2) : ℝ :=
  fderiv ℝ f x (V x) + (∑ i, jac V x i i) * f x

theorem density_integral (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    Integrable (densityDerivative V f) ∧ (∫ x, densityDerivative V f x) = 0 := by
  let D := fun i : Fin 3 => fun x : Point 2 => V x i * fderiv ℝ f x (axis i)
  let E := fun i : Fin 3 => fun x : Point 2 => jac V x i i * f x
  have he : densityDerivative V f = fun x => ∑ i, (D i x + E i x) := by
    funext x
    have hh : (∑ i, V x i * fderiv ℝ f x (axis i)) = fderiv ℝ f x (V x) :=
      ward_directional _ _
    simp only [densityDerivative,D,E,Finset.sum_add_distrib,hh,Finset.sum_mul]
  have ht (i : Fin 3) :=
    transpose_integrable (F := fun x => V x i) (axis (d := 2) i) hf hc
      (fun _ _ => (contDiff_pi.mp hV i).contDiffAt)
  have hi (i : Fin 3) : Integrable (fun x => D i x + E i x) :=
    (ht i).1.add (ht i).2.1
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hdi : Integrable (D i) := (ht i).1
  have hei : Integrable (E i) := (ht i).2.1
  have heq : (∫ x, D i x) = -∫ x, E i x := (ht i).2.2
  rw [integral_add hdi hei,heq,neg_add_cancel]

theorem component_weight_smooth (hW : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ g) (a b : Fin 3) :
    ContDiff ℝ ∞ (fun p => weight W g p a b) :=
  ((hg.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := axis a))).mul (contDiff_pi.mp hW b)

theorem flat_weight_near (hflat : Flat y g) (hx : x ∈ Set.range y) (W : Point 2 → Point 2) :
    ∀ᶠ p in 𝓝 x, weight W g p = 0 := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨c,hc⟩ := hflat i
  exact hc.eventuallyEq_nhds.mono fun _ hp => weight_zero W hp

theorem prepend_smooth (y : Config 2 m) :
    ContDiff ℝ ∞ (fun p : Point 2 => (Fin.cons p y : Config 2 (m+1))) := by
  refine contDiff_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact contDiff_id
  | succ j => simp only [Fin.cons_succ]; exact contDiff_const

theorem smooth_T (hH : PointSource.Joint ν Y H) (hy : Function.Injective y)
    (hW : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ g) (hflat : Flat y g) :
    ContDiff ℝ ∞ (fun p => T H τ l y (weight W g p) p) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p ∈ Set.range y
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [flat_weight_near hflat hp W] with q hq
    rw [hq,T_zero]
  have hi := Fin.cons_injective_iff.mpr ⟨hp,hy⟩
  unfold T
  refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
  exact ((component_weight_smooth hW hg a b).contDiffAt.div_const 2).mul
    ((hH.analytic (Fin.cons (τ (a,b)) l) hi).contDiffAt.comp p (prepend_smooth y).contDiffAt)

theorem compact_T (hc : HasCompactSupport g) :
    HasCompactSupport (fun p => T H τ l y (weight W g p) p) := by
  refine hc.mono' fun p hp => ?_
  by_contra h
  apply hp
  have he : g =ᶠ[𝓝 p] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
  change T H τ l y (weight W g p) p = 0
  rw [weight_zero W he,T_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
