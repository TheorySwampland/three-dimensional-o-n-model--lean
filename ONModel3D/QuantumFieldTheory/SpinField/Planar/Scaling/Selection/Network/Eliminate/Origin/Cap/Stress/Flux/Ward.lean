module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Support

/-! The Ward identity for a motion with a special conformal tail.
The outer cutoff contributes only a charge which tends to zero. -/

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

open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth killing)

variable {A L d : ℝ}

theorem free_far (hz : Free₀ R₀ z) (hd : 10*R₀ < d) (ho : ∀ i, ‖z i‖ < d)
    {y : Point 2} (hy : d ≤ ‖y‖) : Free₀ R₀ (Fin.cons y z) := by
  refine free_add hz (hd.trans_le hy) ?_
  rintro ⟨i,rfl⟩
  exact (ho i).not_ge hy

theorem Motion.enlarge_work (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (S : Scene hν s T W κ M δ m X U K Λ) (he : Ends V A L)
    (hd : 0 < d) (hd₁ : 10*R₀ < d) (hl : L < d) (ho : ∀ i, ‖z i‖ < d) :
    (∫ y, shearWork (tensorAt Λ Δ W η z) (fun u => enlarge d u • V u) y) =
      (∫ y, shearWork (tensorAt Λ Δ W η z) V y) + charge (tensorAt Λ Δ W η z) (velocity A) (enlarge d) := by
  let H := tensorAt Λ Δ W η z
  have hi : Integrable (density H (velocity A) (enlarge d)) := by
    refine (density_continuous (enlarge_smooth d) (velocity_smooth A).continuous (fun y hy =>
      S.tensor_continuousAt η (free_far hz hd₁ ho (enlarge_slope hd hy)))).integrable_of_hasCompactSupport ?_
    exact ((enlarge_compact hd).fderiv ℝ).isCompact.of_isClosed_subset
      (isClosed_tsupport _) (density_support _ _ _)
  rw [charge,← integral_add (h.integrable hz S he) hi]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change shearWork H (fun u => enlarge d u • V u) y = shearWork H V y + density H (velocity A) (enlarge d) y
  by_cases hy : ‖y‖ < d
  · have hu := enlarge_one hd hy
    have hg : (fun u => enlarge d u • V u) =ᶠ[𝓝 y] V :=
      hu.mono fun u hu' => (congrArg (· • V u) hu').trans (one_smul ℝ _)
    simp [shearWork,Flow.shear_congr hg,density,hu.fderiv_eq]
  · have hf := free_far hz hd₁ ho (not_lt.mp hy)
    have hv := he.nearby (hl.trans_le (not_lt.mp hy))
    have hg : (fun u => enlarge d u • V u) =ᶠ[𝓝 y] fun u => enlarge d u • velocity A u :=
      hv.mono fun u hu => congrArg (enlarge d u • ·) hu
    have ha : shearWork H (fun u => enlarge d u • V u) y = density H (velocity A) (enlarge d) y := by
      refine Eq.trans ?_ ((work_power S η _ hf).trans
        (power_cut S η (velocity_smooth A) (killing A) (enlarge_smooth d) hf))
      rw [shearWork,shearWork,Flow.shear_congr hg]
    rw [ha,shearWork,Flow.shear_congr hv,Flow.shear_killing (killing A)]
    simp [Planar.Stress.Fixed.contraction]

theorem Motion.ward (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (S : Scene hν s T W κ M δ m X U K Λ) (he : Ends V A L)
    (hf : Decays (tensorAt Λ Δ W η z)) :
    (∫ y, shearWork (tensorAt Λ Δ W η z) V y) =
      fderiv ℝ (mean Λ Δ W η) z (V ∘ z) + (∑ i, r i) * mean Λ Δ W η z := by
  have ht := (hf.limit A).const_add (∫ y, shearWork (tensorAt Λ Δ W η z) V y)
  rw [add_zero] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  have ho : ∀ᶠ d : ℝ in atTop, ∀ i, ‖z i‖ < d := eventually_all.mpr fun i => eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (10*R₀),eventually_gt_atTop L,ho]
    with d hd hd₁ hl hm
  rw [← h.enlarge_work hz S he hd hd₁ hl hm]
  have hc := (h.restrict (enlarge_smooth d) (fun i => enlarge_one hd (hm i))).compact hz S
    (enlarge_compact hd).smul_right
  have hv : (fun u => enlarge d u • V u) ∘ z = V ∘ z := by
    funext i
    rw [Function.comp_apply,(enlarge_one hd (hm i)).self_of_nhds,one_smul]
    rfl
  rw [hv] at hc
  exact hc.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
