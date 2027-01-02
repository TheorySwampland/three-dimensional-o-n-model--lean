module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
import Mathlib.Tactic.Positivity

/-! Approximate each measurable magnetic test by compact cylinders valued in the same unit interval. The error is measured on the target law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open Division (UnitTest integral_distance first_le clip_distance pull)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one)
open Finset
variable {F G : ℕ → Field 2 → ℝ}

structure Approx (μ : FieldLaw 2) (X : Φ → ℝ) (F : ℕ → Φ → ℝ) : Prop where
  original : UnitTest X
  bounded : ∀ n, UnitTest (F n)
  close : Tendsto (fun n => ∫ ω, |X ω - F n ω| ∂μ.toMeasure) atTop (𝓝 0)

open scoped BoundedContinuousFunction

theorem clip_cylinder (hy : Exterior.Cylinder U Y) : Exterior.Cylinder U (clip ∘ Y) := by
  obtain ⟨s,P,rfl⟩ := hy
  let Q : (↥s → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (clip ∘ P) (continuous_const.max (continuous_const.min P.continuous)) 1 fun x => by
      rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (clip_nonneg _)]
      exact clip_le_one _
  exact ⟨s,Q,rfl⟩

theorem approximate (μ : FieldLaw 2) (hx : Measurable[Magnetic.info U] X)
    (hu : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    ∃ F : ℕ → Φ → ℝ, (∀ n, Exterior.Cylinder U (F n)) ∧ Approx μ X F := by
  have hX : UnitTest X := ⟨hx.mono (Magnetic.info_le _) le_rfl,hu⟩
  let e (n : ℕ) : ℝ := 1 / (n+1)
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
  choose f hf he using fun n => Exterior.dense μ hx (hX.two μ.toMeasure) (sq_pos_of_pos (hp n))
  have hc n := clip_cylinder (hf n)
  have hb n : UnitTest (clip ∘ f n) :=
    ⟨(hc n).continuous.measurable,fun ω => ⟨clip_nonneg _,clip_le_one _⟩⟩
  refine ⟨_,hc,hX,hb,squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hm := (hf n).memLp μ.toMeasure
  refine (integral_mono ((hX.integrable _).sub ((hb n).integrable _)).abs
    ((hX.integrable _).sub (hm.integrable one_le_two)).abs
    (fun ω => clip_distance (hu ω) (f n ω))).trans ?_
  exact (first_le (hX.two _) hm).trans ((Real.sqrt_le_sqrt (he n).le).trans_eq
    (Real.sqrt_sq (hp n).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
