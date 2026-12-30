module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Residual

/-! Local conditions on a velocity. Subtract the conformal fields
at the marks with separate cutoffs. The difference has free support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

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

open Thermal.Exclusion.Delete.Exterior.Shell.Flow (shear shear_pair symmetric_sum)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork

variable {z : Config 2 n} {η : Fin n → Mark} {V : Point 2 → Point 2} {r : Fin n → ℝ}
    {χ : Fin n → Point 2 → ℝ} {B : Fin n → Point 2 → Point 2}

structure Motion (R₀ Δ : ℝ) (η : Fin n → Mark) (z : Config 2 n)
    (V : Point 2 → Point 2) (r : Fin n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  inner : ∀ y ∉ beyond R₀, V =ᶠ[𝓝 y] fun _ => 0
  match_at : ∀ i, ∃ B, Acts Δ (z i) (η i) B (r i) ∧ V =ᶠ[𝓝 (z i)] B

theorem Motion.restrict (h : Motion R₀ Δ η z V r) {ψ : Point 2 → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (ho : ∀ i, ψ =ᶠ[𝓝 (z i)] fun _ => 1) :
    Motion R₀ Δ η z (fun y => ψ y • V y) r := by
  refine ⟨hs.smul h.smooth,fun y hy => ?_,fun i => ?_⟩
  · filter_upwards [h.inner y hy] with u hu
    simp [hu]
  · obtain ⟨B,hB,hg⟩ := h.match_at i
    refine ⟨B,hB,?_⟩
    filter_upwards [ho i,hg] with u hu hv
    rw [hu,hv,one_smul]

theorem locally_flat {y : Point 2} {P : Point 2 → Point 2} (h : V =ᶠ[𝓝 y] P) (hk : Killing P) :
    y ∉ tsupport (shear V) :=
  notMem_tsupport_iff_eventuallyEq.mpr (h.eventually_nhds.mono fun u hu =>
    (Flow.shear_congr hu).trans (Flow.shear_killing hk u))

theorem Motion.shear_safe (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z) {y : Point 2} (hy : y ∈ tsupport (shear V)) :
    Free₀ R₀ (Fin.cons y z) := by
  refine free_add hz (Classical.byContradiction fun he =>
    locally_flat (h.inner y he) (Killing.constant _) hy) ?_
  rintro ⟨i,rfl⟩
  obtain ⟨P,hP,hg⟩ := h.match_at i
  exact locally_flat hg hP.killing hy

theorem Motion.flat (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    {y : Point 2} (hy : ¬ Free₀ R₀ (Fin.cons y z)) : shear V y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => hy (h.shear_safe hz hm)

theorem Motion.remainder (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (ht : ∀ i, Surrounds R₀ z i (χ i)) (hg : ∀ i, V =ᶠ[𝓝 (z i)] B i) :
    ∀ y ∈ tsupport (V - ∑ i, fun u => χ i u • B i u), Free₀ R₀ (Fin.cons y z) := by
  intro y hy
  refine free_add hz ?_ ?_
  · by_contra he
    have hn : ∀ᶠ u in 𝓝 y, ∀ i, χ i u = 0 :=
      eventually_all.mpr fun i => notMem_tsupport_iff_eventuallyEq.mp fun hm => he ((ht i).outside _ hm)
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
    filter_upwards [h.inner y he,hn] with u hu hu'
    simp [Finset.sum_apply,hu,hu']
  · rintro ⟨i,rfl⟩
    have hn : ∀ᶠ u in 𝓝 (z i), ∀ k, k ≠ i → χ k u = 0 := by
      refine eventually_all.mpr fun k => ?_
      by_cases hk : k = i
      · exact .of_forall fun _ h' => (h' hk).elim
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ((ht k).apart i (Ne.symm hk))] with u hu _
      exact hu
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
    filter_upwards [hg i,hn,(ht i).center] with u hu hu' hu''
    rw [Pi.sub_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk => by
      rw [hu' k hk,zero_smul]),hu,hu'',one_smul,sub_self,Pi.zero_apply]

theorem Motion.residual_power (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (S : Scene hν s T W κ M δ m X U K Λ) (ht : ∀ i, Surrounds R₀ z i (χ i))
    (ha : ∀ i, Acts Δ (z i) (η i) (B i) (r i)) (hg : ∀ i, V =ᶠ[𝓝 (z i)] B i) (y : Point 2) :
    power (tensorAt Λ Δ W η z) (V - ∑ i, fun u => χ i u • B i u) y =
      shearWork (tensorAt Λ Δ W η z) V y - ∑ i, density (tensorAt Λ Δ W η z) (B i) (χ i) y := by
  by_cases hy : Free₀ R₀ (Fin.cons y z)
  · rw [power_sub_sum (B := fun i u => χ i u • B i u) _ h.smooth (fun i => (ht i).smooth.smul (ha i).smooth),work_power S η V hy]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ =>
      power_cut S η (ha i).smooth (ha i).killing (ht i).smooth hy)
  · have he (i) : fderiv ℝ (χ i) y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hy ((ht i).slope y hm)
    rw [power_vanish _ (fun hm => hy (h.remainder hz ht hg y hm))]
    simp [shearWork,Planar.Stress.Fixed.contraction,h.flat hz hy,density,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
