module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Travel.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Support
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate the shear work against a magnetic window. At every
point in its support the shear is kept away from the configuration,
so the order of the two integrals may be exchanged. -/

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

def stressAt (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (b : Block) (x : Config 2 b.n) : Point 2 → Tensor :=
  tensorAt Λ Δ W (Window.marks u b) (Window.config R u ρ t x)

def pointWork (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (b : Block) (x : Config 2 b.n) (y : Point 2) : ℝ :=
  Window.weight b x * (R^3)^u.length *
    shearWork (stressAt Λ Δ W R u ρ t b x) (Travel.field R u ρ t) y

def blockWork (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (b : Block) (x : Config 2 b.n) : ℝ :=
  (R^3)^u.length * ∫ y, shearWork (stressAt Λ Δ W R u ρ t b x) (Travel.field R u ρ t) y

theorem point_integrable (S : Scene hν s T W κ M δ m X U K Λ) (hρ : 8192 < ρ)
    (hr : Ready ρ t) (hu : Valid u) (hD : Present R ρ D) (j : ι) :
    Integrable (Function.uncurry (pointWork Λ Δ W R u ρ t (D.term j))) (volume.prod volume) := by
  let b := D.term j
  let V := Travel.field R u ρ t
  have he : Flux.Ends V (ρ*R) (100*R) := Travel.field_outer S.size hr hu
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr ?_) ?_
  · rintro ⟨x,y⟩
    by_cases hx : x ∈ tsupport (Window.weight (D.term j))
    · have hf := hD.free S.size hρ j hx
      have hc := (Travel.field_motion (Δ := Δ) S.size hr hu b hf).joint_work
        (Window.config_free S.size hr hu hf) S y
      have ht : Continuous (fun p : Config 2 b.n × Point 2 => (Window.config R u ρ t p.1,p.2)) :=
        ((Window.config_continuous _ _ _ _).comp continuous_fst).prodMk continuous_snd
      have hh := hc.comp (x := (x,y))
        (f := fun p : Config 2 b.n × Point 2 => (Window.config R u ρ t p.1,p.2)) ht.continuousAt
      exact ((((Window.weight_continuous b).comp continuous_fst).continuousAt.mul continuousAt_const).mul hh)
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)] with p hp
      simp [Function.uncurry,pointWork,hp]
  · refine HasCompactSupport.intro ((Window.weight_compact (hD.compact j)).isCompact.prod he.compact.isCompact) ?_
    rintro ⟨x,y⟩ hy
    by_cases hx : x ∈ tsupport (Window.weight (D.term j))
    · have hz : shear V y = 0 := image_eq_zero_of_notMem_tsupport fun ht => hy ⟨hx,ht⟩
      simp [Function.uncurry,pointWork,shearWork,Planar.Stress.Fixed.contraction,← show V =
        Travel.field R u ρ t from rfl,hz]
    · simp [Function.uncurry,pointWork,image_eq_zero_of_notMem_tsupport hx]

variable [Fintype ι]

def marginal (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (D : Planar.Stress.Multiple.Expansion.Window.Table ι) (R : ℝ) (u : Slots) (ρ t : ℝ) (y : Point 2) : ℝ :=
  ∑ j, D.coeff j * ∫ x, pointWork Λ Δ W R u ρ t (D.term j) x y

def sweep (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (D : Planar.Stress.Multiple.Expansion.Window.Table ι) (R : ℝ) (u : Slots) (ρ t : ℝ) : ℝ :=
  ∑ j, D.coeff j * ∫ x, Window.weight (D.term j) x * blockWork Λ Δ W R u ρ t (D.term j) x

theorem marginal_integral (S : Scene hν s T W κ M δ m X U K Λ) (hρ : 8192 < ρ)
    (hr : Ready ρ t) (hu : Valid u) (hD : Present R ρ D) :
    (∫ y, marginal Λ Δ W D R u ρ t y) = sweep Λ Δ W D R u ρ t := by
  have hi := point_integrable S hρ hr hu hD
  have him (j : ι) : Integrable (fun y => D.coeff j * ∫ x, pointWork Λ Δ W R u ρ t (D.term j) x y) :=
    (hi j).integral_prod_right.const_mul _
  unfold marginal sweep
  rw [integral_finsetSum _ fun j _ => him j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,← integral_integral_swap (hi j)]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun x => ?_))
  change (∫ y, pointWork Λ Δ W R u ρ t (D.term j) x y) =
    Window.weight (D.term j) x * blockWork Λ Δ W R u ρ t (D.term j) x
  rw [blockWork,← mul_assoc,← integral_const_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve
end
