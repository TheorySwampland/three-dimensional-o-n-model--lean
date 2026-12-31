module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Square
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each conditional second moment is bounded by the variance
and two squared errors on the hidden sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise

open Critical MeasureTheory Filter Reference
open UniqueCFT.Report (Law)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {h : ℝ} {n : ℕ}

open StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Recovery.Letter
open scoped Classical

variable {W : Reader (A × Tag.Bits)} {j : Fin 2} {f ψ : RealTest} {S : Finset Site}
    {w : Site → ℝ} {m : ℕ} {C K c p : ℝ}

variable {X : Field 2 → ℝ}

def read (c : ℝ) (j : Fin 2) (S : Finset Site) (w : Site → ℝ) (y : Site → A × Tag.Bits) :=
  c⁻¹ * estimate S w (Tag.mark j) y

omit [Fintype A] in
theorem read_depends (c : ℝ) (j : Fin 2) (S : Finset Site) (w : Site → ℝ) :
    DependsOn (read (A := A) c j S w) (S : Set Site) := fun _ _ h =>
  congrArg (c⁻¹ * ·) (depends S w (Tag.mark j) h)

theorem bias (n : ℕ) (h : ℝ) (S : Finset Site) (w : Site → ℝ) (ω : Field 2)
    (hx : ∀ ω, X ω = (W.law ω).mean (Tag.mark j) - c * ω (componentTest j ψ)) :
    predicted (fine h n W) S w (Tag.mark j) ω =
      loss h n X S w ω + c * leg h n ψ j S w ω := by
  rw [predicted,loss,leg,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx,fine_read]
  ring

variable [MeasurableSpace (A × Tag.Bits)] [MeasurableSingletonClass (A × Tag.Bits)]

theorem estimate_mem (j : Fin 2) (S : Finset Site) (w : Site → ℝ)
    (ρ : Measure (Site → A × Tag.Bits)) [IsProbabilityMeasure ρ] :
    MemLp (estimate S w (Tag.mark j)) 2 ρ := by
  have hm (i : Site) : MemLp (fun y : Site → A × Tag.Bits => Tag.mark j (y i)) 2 ρ := by
    refine MemLp.of_bound ?_ 1 (.of_forall fun y => ?_)
    · exact ((measurable_of_finite (Tag.mark j)).comp (measurable_pi_apply i)).aestronglyMeasurable
    rw [Real.norm_eq_abs,Tag.abs_mark]
  exact memLp_finsetSum S fun i _ => (hm i).const_mul (w i)

theorem read_mem (c : ℝ) (j : Fin 2) (S : Finset Site) (w : Site → ℝ)
    (ρ : Measure (Site → A × Tag.Bits)) [IsProbabilityMeasure ρ] : MemLp (read c j S w) 2 ρ :=
  (estimate_mem j S w ρ).const_mul c⁻¹

theorem Window.error (a : Window S w m h K) (n : ℕ) (hc : 0 < c) (ω : Field 2)
    (hx : ∀ ω, X ω = (W.law ω).mean (Tag.mark j) - c * ω (componentTest j ψ)) (r : ℝ) :
    (∫ y, (read c j S w y-r)^2 ∂(fine h n W).given ω) ≤
      3*c⁻¹^2 * (K^2*(width m:ℝ)^(2*h-3) + loss h n X S w ω ^ 2) +
        3 * (leg h n ψ j S w ω - r)^2 := by
  let U := fine h n W
  let E := estimate S w (Tag.mark (A := A) j)
  let b := predicted U S w (Tag.mark j) ω
  let d := loss h n X S w ω
  let l := leg h n ψ j S w ω
  have he : b = d + c*l := bias n h S w ω hx
  have ht : MemLp E 2 (U.given ω) := estimate_mem j S w (U.given ω)
  have hi := (ht.sub (memLp_const b)).integrable_sq
  have hu : (∫ y, (E y-b)^2 ∂U.given ω) ≤ K^2*(width m:ℝ)^(2*h-3) :=
    (square U ω a.small (fun y => (Tag.abs_mark j y).le)).trans a.card
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((hi.add (integrable_const (d^2))).const_mul (3*c⁻¹^2)).add (integrable_const (3*(l-r)^2)))
    (.of_forall fun y => ?_)).trans ?_
  · have hv : read c j S w y-r = c⁻¹*(E y-b) + c⁻¹*d + (l-r) := by
      change c⁻¹*E y-r = _
      rw [he]
      field_simp
      ring
    simp only [Pi.add_apply,Pi.sub_apply,hv]
    linarith only [sq_nonneg (c⁻¹*(E y-b)-c⁻¹*d),sq_nonneg (c⁻¹*d-(l-r)),
      sq_nonneg (c⁻¹*(E y-b)-(l-r))]
  rw [integral_add' ((hi.add (integrable_const (d^2))).const_mul _) (integrable_const _),
    integral_const_mul,integral_add' hi (integrable_const _)]
  simp only [integral_const,probReal_univ,one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) (by positivity)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise
