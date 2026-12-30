module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Slotted
import Mathlib.Tactic.Ring

/-! A finite tensor contraction commutes with each magnetic integral
and with the finite sum over its table. -/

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
    {Δ R : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid)
open Thermal.Exclusion.Delete.Exterior.Packing (sites)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready shear)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Planar.Stress.Multiple.Expansion.Window (Block)

variable {ρ t : ℝ} {u : Slots} {b : Block}
    {ι : Type} {A D : Planar.Stress.Multiple.Expansion.Window.Table ι}

open Planar.Stress.Fixed renaming contraction → pair

theorem entry_pair (S : Scene hν s T W κ M δ m X U K Λ) (hb : b.compact) {y : Point 2}
    (hy : ∀ x ∈ tsupport (Window.weight b), Window.clear R u ρ t b (y,x)) (C : Tensor) :
    pair (Window.entry Λ Δ W R u ρ t b y) C =
      R^3 * ∫ x, Window.weight b x * (R^3)^u.length * pair (stressAt Λ Δ W R u ρ t b x (R • y)) C := by
  let f (a d : Fin 3) (x : Config 2 b.n) := Window.density Λ Δ W R u ρ t b a d (y,x)
  have hi (a d : Fin 3) : IntegrableOn (fun x => f a d x * C a d) (tsupport (Window.weight b)) := by
    refine Integrable.mul_const ?_ _
    refine ContinuousOn.integrableOn_compact (Window.weight_compact hb).isCompact fun x hx => ?_
    exact ((Window.density_continuous S a d (y,x) (hy x hx)).comp
      (f := fun x => (y,x)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  change (∑ a, ∑ d, (∫ x in tsupport (Window.weight b), f a d x) * C a d) = _
  simp_rw [← integral_mul_const,← integral_finsetSum _ fun d _ => hi _ d]
  rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hi a d,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => by
      simp [f,Window.density,image_eq_zero_of_notMem_tsupport hx]),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [f,Window.density,stressAt,pair,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  ring

variable [Fintype ι]

theorem pair_sum {T : ι → Tensor} {H : Tensor} {w : ι → ℝ}
    (h : ∀ a d, H a d = ∑ i, w i * T i a d) (C : Tensor) :
    pair H C = ∑ i, w i * pair (T i) C := by
  simp only [pair,h,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem window_pair (S : Scene hν s T W κ M δ m X U K Λ) (hD : D.compact) {y : Point 2}
    (hy : ∀ i x, x ∈ tsupport (Window.weight (D.term i)) → Window.clear R u ρ t (D.term i) (y,x))
    {H : Tensor} (h : ∀ a d, H a d = ∑ i, D.coeff i * Window.entry Λ Δ W R u ρ t (D.term i) y a d) :
    pair H (shear (Travel.field R u ρ t) (R • y)) = R^3 * marginal Λ Δ W D R u ρ t (R • y) := by
  rw [pair_sum (T := fun i => Window.entry Λ Δ W R u ρ t (D.term i) y) (w := D.coeff) h,
    marginal,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_pair S (hD i) (hy i),mul_left_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve
end
