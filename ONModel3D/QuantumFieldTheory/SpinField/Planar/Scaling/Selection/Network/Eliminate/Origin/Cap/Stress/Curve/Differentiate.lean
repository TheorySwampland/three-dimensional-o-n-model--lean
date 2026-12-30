module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Joint
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Differentiate a compactly supported integral. Joint first derivatives
on the support supply a bound valid on a common time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (Tensor magneticExtension)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux (jac)
open Planar.Stress.WardFlux.Single (Killing)
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

theorem mean_regular (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    {z : Config 2 n} (hz : Free₀ R₀ z) : ContDiffAt ℝ 1 (mean Λ Δ W η) z :=
  contDiffAt_one_iff.mpr ⟨fderiv ℝ (mean Λ Δ W η),_,(free_open R₀ n).mem_nhds hz,
    fun _ h => (Flux.joint_continuous S η h).continuousWithinAt,
    fun _ h => (Flux.joint_derivative S η h).differentiableAt.hasFDerivAt⟩

theorem weighted_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [OpensMeasurableSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {t : ℝ} {w : E → ℝ} {f : ℝ × E → ℝ} {v : E → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hf : ∀ x ∈ tsupport w, ContDiffAt ℝ 1 f (t,x))
    (hd : ∀ x ∈ tsupport w, HasDerivAt (fun s => f (s,x)) (v x) t) :
    HasDerivAt (fun s => ∫ x, w x * f (s,x)) (∫ x, w x * v x) t := by
  let P := tsupport w
  let G (s : ℝ) (x : E) := w x * f (s,x)
  let D (s : ℝ) (x : E) := w x * fderiv ℝ f (s,x) (1,0)
  have hP : IsCompact P := hc.isCompact
  obtain ⟨L,hL,hl,h⟩ := Flux.tube (x := t) hP
    (isOpen_interior (s := {q | ContDiffAt ℝ 1 f q}))
    (fun x hx => mem_interior_iff_mem_nhds.mpr ((hf x hx).eventually (by simp)))
  have ha (s : ℝ) (hs : s ∈ L) (x : E) (hx : x ∈ P) : ContDiffAt ℝ 1 f (s,x) :=
    interior_subset (h (a := (s,x)) ⟨hs,hx⟩)
  have hg (s : ℝ) (hs : s ∈ L) : ContinuousOn (G s) P := by
    intro x hx
    exact (hw.continuousAt.mul ((ha s hs x hx).continuousAt.comp (f := fun y => (s,y))
      (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have hh : ContinuousOn (fun p : ℝ × E => D p.1 p.2) (L ×ˢ P) := fun p hp =>
    ((hw.comp continuous_snd).continuousAt.mul
      (((ha _ hp.1 _ hp.2).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hL.prod hP).exists_bound_of_continuousOn hh
  have ht : t ∈ L := mem_of_mem_nhds hl
  have h₁ (s : ℝ) (hs : s ∈ L) (x : E) (hx : x ∈ P) : HasDerivAt (G · x) (D s x) s :=
    (((ha s hs x hx).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).const_mul _
  have hm : AEStronglyMeasurable (D t) (volume.restrict P) :=
    (hh.comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)).aestronglyMeasurable hP.measurableSet
  have ae := ae_restrict_mem (μ := volume) hP.measurableSet
  have h₂ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict P)
    (F := G) (F' := D) (bound := fun _ => C) hl
    ((show ∀ᶠ s in 𝓝 t, s ∈ L from hl).mono fun s hs => (hg s hs).aestronglyMeasurable hP.measurableSet)
    ((hg t ht).integrableOn_compact hP) hm
    (ae.mono fun x hx s hs => hC (s,x) ⟨hs,hx⟩)
    (integrableOn_const hP.measure_lt_top.ne)
    (ae.mono fun x hx s hs => h₁ s hs x hx)).2
  have he (s : ℝ) : (∫ x, w x * f (s,x)) = ∫ x in P, G s x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _).symm
  have he' : (∫ x, w x * v x) = ∫ x in P, D t x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P) (f := fun x => w x * v x)
      (fun _ hx => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _)]
    exact setIntegral_congr_fun hP.measurableSet fun x hx =>
      ((hd x hx).const_mul (w x)).unique (h₁ t ht x hx)
  simp_rw [he,he']
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve
end
