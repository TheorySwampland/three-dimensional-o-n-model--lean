module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Screen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A fixed cutoff continues to isolate the same mark when the other
points move a little. Its charge then depends continuously on all the points. -/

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

/-- A compact neighbourhood of the parameter, valid on the whole compact set. -/
theorem tube {E G : Type*} [TopologicalSpace E] [LocallyCompactSpace E] [TopologicalSpace G]
    {x : E} {P : Set G} {D : Set (E × G)} (hP : IsCompact P) (ho : IsOpen D)
    (hs : ∀ y ∈ P, (x,y) ∈ D) :
    ∃ L : Set E, IsCompact L ∧ L ∈ 𝓝 x ∧ L ×ˢ P ⊆ D := by
  have hsub : ({x} : Set E) ×ˢ P ⊆ D := by
    rintro ⟨u,y⟩ ⟨hx,hy⟩
    change u = x at hx
    subst u
    exact hs y hy
  obtain ⟨U,V,hU,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton hP ho hsub
  obtain ⟨L,hL,hl,hlu⟩ := exists_compact_subset hU (hu (Set.mem_singleton _))
  exact ⟨L,hL,mem_interior_iff_mem_nhds.mp hl,(Set.prod_mono hlu hv).trans h⟩

theorem integral_continuous {E G : Type*} [TopologicalSpace E] [LocallyCompactSpace E] [FirstCountableTopology E]
    [TopologicalSpace G] [T2Space G] [MeasureSpace G] [OpensMeasurableSpace G]
    [IsLocallyFiniteMeasure (volume : Measure G)] {x : E} {P : Set G} {D : Set (E × G)}
    (hP : IsCompact P) (ho : IsOpen D) (hs : ∀ y ∈ P, (x,y) ∈ D)
    {f : E × G → ℝ} (hf : ∀ p ∈ D, ContinuousAt f p) :
    ContinuousAt (fun u => ∫ y in P, f (u,y)) x := by
  obtain ⟨L,hL,hl,h⟩ := tube hP ho hs
  have hc : ContinuousOn f (L ×ˢ P) := fun p hp => (hf p (h hp)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hL.prod hP).exists_bound_of_continuousOn hc
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrableOn_const hP.measure_lt_top.ne) ?_
  · filter_upwards [hl] with u hu
    have hy : ContinuousOn (fun y => f (u,y)) P :=
      hc.comp (f := fun y => (u,y)) (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hu,hy⟩)
    exact hy.aestronglyMeasurable hP.measurableSet
  · filter_upwards [hl] with u hu
    exact (ae_restrict_mem hP.measurableSet).mono fun y hy => hC _ ⟨hu,hy⟩
  · exact (ae_restrict_mem hP.measurableSet).mono fun y hy =>
      (hf _ (hs y hy)).comp (f := fun u => (u,y)) (continuous_id.prodMk continuous_const).continuousAt

variable {χ : Point 2 → ℝ} {z : Config 2 n} {x : Point 2} {V : Point 2 → Point 2}

theorem free_pair_open (R₀ : ℝ) (n : ℕ) :
    IsOpen {p : Config 2 n × Point 2 | Free₀ R₀ (Fin.cons p.2 p.1)} :=
  (free_open R₀ (n+1)).preimage (cons_continuous continuous_snd continuous_fst)

theorem Screen.nearby (h : Screen R₀ x z χ) :
    ∀ᶠ p in 𝓝 (z,x), Screen R₀ p.2 p.1 χ := by
  obtain ⟨L,_,hl,hs⟩ := tube h.compact.isCompact (free_pair_open R₀ n) (x := z) h.safe
  filter_upwards [continuous_fst.continuousAt.eventually hl,
    continuous_snd.continuousAt.eventually h.one.eventually_nhds] with p hp hp'
  exact ⟨h.smooth,h.compact,fun y hy => hs (a := (p.1,y)) ⟨hp,hy⟩,hp'⟩

theorem charge_continuous (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : ∀ y ∈ tsupport (fderiv ℝ χ), Free₀ R₀ (Fin.cons y z)) (hV : Continuous V) :
    ContinuousAt (fun u => charge (tensorAt Λ Δ W η u) V χ) z := by
  let f (p : Config 2 n × Point 2) := density (tensorAt Λ Δ W η p.1) V χ p.2
  have he (u : Config 2 n) : charge (tensorAt Λ Δ W η u) V χ = ∫ y in tsupport (fderiv ℝ χ), f (u,y) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    exact image_eq_zero_of_notMem_tsupport fun hm => hy (density_support _ _ _ hm)
  simp_rw [he]
  refine integral_continuous (hc.fderiv ℝ).isCompact (free_pair_open R₀ n) hs ?_
  intro p hp
  have ht := S.tensor_continuous η hp
  unfold f density
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (((((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_snd).continuousAt.mul
    (((continuous_apply j).comp hV).comp continuous_snd).continuousAt).mul
    (continuousAt_pi.mp (continuousAt_pi.mp ht i) j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
