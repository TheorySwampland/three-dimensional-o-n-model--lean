module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Differentiate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Travel.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The joint derivative along the physical motion. The logarithmic
rates from the two Kelvin weights are precisely the magnetic terms of
the Ward identity. -/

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

variable {P : ℝ}

def blockMean (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (b : Block) (x : Config 2 b.n) : ℝ :=
  (R^3)^u.length * mean Λ Δ W (Window.marks u b) (Window.config R u ρ t x)

def transported (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ : ℝ) (b : Block) (p : ℝ × Config 2 b.n) : ℝ :=
  multiplier Δ (ρ*R) p.1 p.2 *
    blockMean Λ Δ W R u ρ p.1 b (Cap.transport (ρ*R) p.1 ∘ p.2)

theorem path_smooth (hR : 0 < R) (hρ : 8192 < ρ) (hr : Ready ρ t) (hu : Valid u)
    {x : Config 2 n} (hx : ∀ i, x i 0 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Config 2 n =>
      Window.config R u ρ p.1 (Cap.transport (ρ*R) p.1 ∘ p.2)) (t,x) := by
  refine contDiffAt_pi.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [Window.config,Fin.append_left]
    exact (Travel.centre_smooth hR hr hu i).comp (t,x) (f := Prod.fst) contDiffAt_fst
  | right i =>
    simp only [Window.config,Fin.append_right,Function.comp_apply]
    have hs := mul_pos (show 0 < ρ by linarith only [hρ]) hR
    exact (Window.transport_smooth hs (hx i) t).comp (t,x)
      (f := fun p : ℝ × Config 2 n => (p.1,p.2 i)) (parameter_smooth i).contDiffAt

theorem transported_regular (S : Scene hν s T W κ M δ m X U K Λ)
    (hρ : 8192 < ρ) (hr : Ready ρ t) (hu : Valid u)
    {x : Config 2 b.n} (hx : ∀ i, x i 0 ≠ 0) (hy : Free₀ (128*R) (Cap.transport (ρ*R) t ∘ x)) :
    ContDiffAt ℝ 1 (transported Λ Δ W R u ρ b) (t,x) := by
  have hs := mul_pos (show 0 < ρ by linarith only [hρ]) S.size
  have hm := mean_regular S (Window.marks u b) (Window.config_free S.size hr hu hy)
  have hp : ContDiffAt ℝ 1 (fun p : ℝ × Config 2 b.n =>
      Window.config R u ρ p.1 (Cap.transport (ρ*R) p.1 ∘ p.2)) (t,x) :=
    (path_smooth S.size hρ hr hu hx).of_le (by simp)
  have hc := hm.comp (t,x) (f := fun p : ℝ × Config 2 b.n =>
      Window.config R u ρ p.1 (Cap.transport (ρ*R) p.1 ∘ p.2)) hp
  exact ((multiplier_smooth Δ hs hx t).of_le (by simp)).mul (contDiffAt_const.mul hc)

theorem rate_sum (Δ R ρ : ℝ) (u : Slots) (x : Config 2 n) :
    ∑ i, Travel.rates Δ R u ρ x i = ∑ i, primaryRate Δ (velocity (ρ*R)) (x i) := by
  rw [Fin.sum_univ_add]
  simp [Travel.rates]

theorem transported_derivative (S : Scene hν s T W κ M δ m X U K Λ)
    (hU : (U : Filter ℕ) ≤ atTop) (hX : Input m X P)
    (hρ : 8192 < ρ) (hr : Ready ρ t) (hu : Valid u)
    {x : Config 2 b.n} (hx : ∀ i, x i 0 ≠ 0) (hy : Free₀ (128*R) (Cap.transport (ρ*R) t ∘ x)) :
    HasDerivAt (fun s => transported Λ Δ W R u ρ b (s,x))
      (multiplier Δ (ρ*R) t x * blockWork Λ Δ W R u ρ t b (Cap.transport (ρ*R) t ∘ x)) t := by
  have hs := mul_pos (show 0 < ρ by linarith only [hρ]) S.size
  have hz := Window.config_free S.size hr hu hy
  have hd := (mean_regular S (Window.marks u b) hz).differentiableAt one_ne_zero
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt t (Travel.trajectory S.size hρ hr hu hx hy)
  have h₂ := (multiplier_deriv Δ hs hx t).mul (h₁.const_mul ((R^3)^u.length))
  refine h₂.congr_deriv ?_
  have hm := Travel.field_motion (Δ := Δ) S.size hr hu b hy
  have he : Flux.Ends (Travel.field R u ρ t) (ρ*R) (100*R) := Travel.field_outer S.size hr hu
  have hw := hm.ward hz S he (S.far hU hX _ hz)
  rw [blockWork,stressAt,hw,rate_sum]
  simp only [Function.comp_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve
end
