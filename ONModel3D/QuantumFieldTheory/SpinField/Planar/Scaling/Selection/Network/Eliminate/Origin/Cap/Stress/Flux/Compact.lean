module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Motion

/-! The Ward identity for compactly supported motions of separated
configurations. The charges come from individual marks. -/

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
open Planar.Stress.Fixed (contraction)

variable {z : Config 2 n} {η : Fin n → Mark} {V : Point 2 → Point 2} {r : Fin n → ℝ}
    {χ : Fin n → Point 2 → ℝ} {B : Fin n → Point 2 → Point 2}

theorem Motion.compact_sum (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (S : Scene hν s T W κ M δ m X U K Λ) (hc : HasCompactSupport V)
    (ht : ∀ i, Surrounds R₀ z i (χ i)) (ha : ∀ i, Acts Δ (z i) (η i) (B i) (r i))
    (hg : ∀ i, V =ᶠ[𝓝 (z i)] B i) :
    (∫ y, shearWork (tensorAt Λ Δ W η z) V y) = ∑ i, charge (tensorAt Λ Δ W η z) (B i) (χ i) := by
  let H := tensorAt Λ Δ W η z
  let D (i : Fin n) (u : Point 2) := χ i u • B i u
  let P := V - ∑ i, D i
  have hs : ContDiff ℝ ∞ P := by
    refine h.smooth.sub ?_
    rw [show (∑ i, D i) = fun y => ∑ i, D i y from funext fun _ => Finset.sum_apply ..]
    exact ContDiff.sum fun i _ => (ht i).smooth.smul (ha i).smooth
  have hp : HasCompactSupport P :=
    hc.sub (HasCompactSupport.finset_sum (f := D) (fun i _ => (ht i).compact.smul_right))
  have hf : ∀ y ∈ tsupport P, Free₀ R₀ (Fin.cons y z) := h.remainder hz ht hg
  have hi (i : Fin n) : Integrable (density H (B i) (χ i)) := by
    have ht' := ht i
    refine (density_continuous ht'.smooth (ha i).smooth.continuous (fun y hy =>
      S.tensor_continuousAt _ (ht'.slope y hy))).integrable_of_hasCompactSupport ?_
    exact (ht'.compact.fderiv ℝ).isCompact.of_isClosed_subset (isClosed_tsupport _) (density_support _ _ _)
  have he : shearWork H V = fun y => power H P y + ∑ i, density H (B i) (χ i) y :=
    funext fun y => (eq_sub_iff_add_eq.mp (h.residual_power hz S ht ha hg y)).symm
  change (∫ y, shearWork H V y) = _
  rw [he,integral_add (power_integrable S η hs hp hf) (integrable_finsetSum _ fun i _ => hi i),
    power_zero S η hs hp hf,zero_add,integral_finsetSum _ fun i _ => hi i]
  rfl

theorem Motion.compact (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (S : Scene hν s T W κ M δ m X U K Λ) (hc : HasCompactSupport V) :
    (∫ y, shearWork (tensorAt Λ Δ W η z) V y) =
      fderiv ℝ (mean Λ Δ W η) z (V ∘ z) + (∑ i, r i) * mean Λ Δ W η z := by
  choose B ha hg using h.match_at
  choose χ ht he using fun i => select_charge S η hz i (ha i)
  rw [h.compact_sum hz S hc ht ha hg,joint_apply S η hz,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,Function.comp_apply,(hg i).self_of_nhds]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
