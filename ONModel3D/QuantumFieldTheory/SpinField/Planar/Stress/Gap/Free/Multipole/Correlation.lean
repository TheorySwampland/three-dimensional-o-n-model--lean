module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Common
import Mathlib.Tactic.Linarith

/-! # Decay at the magnetic collision for the physical reflected vector -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Tier (Space basis)
open scoped Topology InnerProductSpace
open Tower.Charge (Realization)
open Physical (Realized norm_point)
open Jet (Section)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {Δ B d : ℝ} {m : ℕ} {x : P.carrier}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : Section P.carrier H} {i : Fin 2}
    (F : Realization P Δ B)

variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)

include hν hS h ht

theorem magnetic_laurent (hφ : Realized F i φ) (he : Endpoint m d)
    (hx : sector F m d x) {u : Point 2} (hu : radius u = 1) :
    Laurent (Jet.gram (carried F φ) x u) := by
  have hh : radius ((1/2:ℝ) • u) = 1/2 := by
    rw [Geometry.radius_smul (by norm_num),hu,mul_one]
  have hinv : inversion ((1/2:ℝ) • u) = (2:ℝ) • u := by
    rw [inversion,hh,smul_smul]
    norm_num
  have hread : Laurent (fun t : ℝ => Tower.Charge.Chart.value F (fun _ : Fin 2 => i)
      x (F.symmetry.J (basis 2) x) ![t • point u,(2:ℝ) • point u]) :=
    Tower.Charge.Chart.radial hν hS h ht F hx.1 hx.2.1 (sector.free F he hx) i _
      ((norm_point u).trans hu)
  refine hread.scale ((1/2:ℝ)^(-2*Δ)) ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht'
  rw [Jet.gram,carried_eq F φ hx.2.1,hφ.gram x x (Jet.good_smul hu ht')
    (Jet.good_smul (r := 1/2) hu (by constructor <;> norm_num)),hh,hinv,Tower.Symmetry.J,
    Tower.planeMotion_basis]
  rfl

theorem magnetic_common (hφ : Realized F i φ) (he : Endpoint m d)
    (q : Jet.Ready (carried F φ) F.action Δ (sector F m d) 1) : q.Common := by
  intro x v w hx hv hw
  apply Subtype.ext
  have hv' := q.tendsto hx hv
  have hw' := q.tendsto hx hw
  simp only [pow_one,carried_eq F φ hx.2.1] at hv' hw'
  exact Tower.Charge.Chart.direction_eq hν hS h ht F hx.1 hx.2.1 (sector.free F he hx) i hφ
    ((norm_point v).trans hv) ((norm_point w).trans hw) hv' hw'

theorem magnetic_limit [CompleteSpace H] (hφ : Realized F i φ)
    (he : Endpoint m d) (hx : sector F m d x)
    (u : Space) (hu : ‖u‖ = 1) :
    Tendsto (fun t : ℝ => t * ‖φ.val x (t • u).ofLp‖) (𝓝[>] 0) (𝓝 0) := by
  have hf := sector.family F hφ m d
  have hδ : Δ < 1 := by linarith [h.upper]
  have q := hf.simple he h.lower hδ (fun _ _ hx' hz =>
    magnetic_laurent F hν hS h ht hφ he hx' hz)
  have hc := magnetic_common F hν hS h ht hφ he q
  have hu' : radius u.ofLp = 1 := (norm_point _).symm.trans hu
  have hu'' := q.norm_limit hf he h.lower hδ hc hx hu'
  rw [carried_eq F φ hx.2.1] at hu''
  exact hu''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole
end
