module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Representation
import Mathlib.Tactic.Ring

/-! A rigid shell charge acts on one central magnetic leg by a vector in the original radial Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (magneticExtension Tensor wardPartial wardPartial_apply)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale flow_outer polarize polarize_single)
open Stress.Multiple.Expansion (outerState)
open Stress.Visible.Spin (Family)
open Stress.WardFlux
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r t s : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ} {V : Family (Space G Δ)}
    {a b i j : Fin 3}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Stress.WardFlux.Single

def Acts (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (V : Family (Space G Δ))
    (m : Fin 2) (U : Point 2 → Point 2) (z : Space G Δ) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n}, Good x →
    ⟪z,state G Δ l x⟫ = radialFactor Δ x *
      localCharge (kernel G Δ d V) (Fin.cons m l) (Fin.cons 0 (inversion ∘ x)) U (bell 4 0)

variable {m : Fin 2} {U : Point 2 → Point 2} {u w : Space G Δ}

theorem Acts.unique (hu : Acts G Δ d V m U u) (hw : Acts G Δ d V m U w) : u = w := by
  apply inner_vector_ext
  intro a
  rw [vector_eq_state,hu _ a.good,hw _ a.good]

theorem exists_action (h : Slice G Δ d V) (R : Representation G (kernel G Δ d V) Δ)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (m : Fin 2) (hu : Continuous U) : ∃ z, Acts G Δ d V m U z := by
  let H := h.kernel_fields hc hb
  choose z hz using fun a b => component R H m a b hu
  refine ⟨∑ a, ∑ b, z a b,?_⟩
  intro n l x hx
  let v := state G Δ l x
  have hi (a b) : Integrable (integrand R m a b U v) :=
    (((dominated R H m a b hu).choose_spec).2 v).1
  have hs (a) : ⟪∑ b, z a b,v⟫ = -(∫ y, ∑ b, integrand R m a b U v y) := by
    rw [sum_inner,integral_finsetSum _ fun b _ => hi a b]
    simp only [hz,Finset.sum_neg_distrib]
  change ⟪∑ a, ∑ b, z a b,v⟫ = _
  rw [sum_inner]
  simp only [hs,Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hi a b),
    localCharge,← integral_const_mul,← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he : fderiv ℝ (bell 4 0) y = -fderiv ℝ mask y :=
    fderiv_const_sub (f := mask) 1
  simp only [current,he,neg_apply,Finset.sum_mul,Finset.mul_sum,mul_neg,Finset.sum_neg_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  by_cases hy : y ∈ transition
  · have hl : (Sum.inl : Fin 2 → Fin 2 ⊕ Tensor) ∘ Fin.cons m l =
        Fin.cons (.inl m) (.inl ∘ l) := Fin.comp_cons ..
    simp only [integrand,Representation.density,Representation.observed,v,
      R.read m l hx _ _ y hy,correlator,entry,hl,normal]
    ring
  have hz : fderiv ℝ mask y = 0 := image_eq_zero_of_notMem_tsupport hy
  simp [integrand,Representation.density,normal,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
