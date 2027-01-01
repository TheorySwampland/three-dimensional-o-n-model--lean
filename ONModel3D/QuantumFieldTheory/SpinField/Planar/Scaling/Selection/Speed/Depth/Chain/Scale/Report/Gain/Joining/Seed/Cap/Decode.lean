module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! A compact mother-cell test outside the deletion becomes a
compact test separated from the unit sphere after recentering.
Keep its amplitude outside the support calculation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Selection.Letter.Packet.Field.Annulus (move_add move_zero)
open QFTInfra.Foundation (Point)
open Recovery.Smooth.Exterior (information)
open Recovery.Smooth.Exterior.Ball (Compact)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)

namespace Inversion

def outside (v : Site) (R : ℕ) := {x : Point 2 | 2*(width R:ℝ) ≤ ‖x-embed v‖}

def pull (m R : ℕ) (v : Site) (f : SpinTest 2) : SpinTest 2 :=
  Dilation.pull (wide R) ((Dilation.pull (reciprocalWidth m) f).compSubConstCLM ℝ
    (-embed (width m • v)))

def ratio (m R : ℕ) := (width m:ℝ)⁻¹ * width R

theorem pull_apply (f : SpinTest 2) (x : Point 2) :
    pull m R v f x = f (ratio m R • x + embed v) := by
  change f ((width m:ℝ)⁻¹ • ((width R:ℝ) • x - -embed (width m • v))) = _
  rw [sub_neg_eq_add,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_add,inv_smul_smul₀
    (Nat.cast_pos.mpr (width_pos m) : (0:ℝ) < width m).ne',smul_smul]
  rfl

theorem compact (f : Compact (outside v R)) (m : ℕ) : HasCompactSupport ⇑(pull m R v f.val) := by
  have hr : 0 < ratio m R := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (width_pos m)))
    (Nat.cast_pos.mpr (width_pos R))
  have he : ⇑(pull m R v f.val) = fun x => f.val (ratio m R • x + embed v) := funext (pull_apply _)
  rw [he]
  exact (f.property.1.comp_homeomorph (Homeomorph.addRight (embed v))).comp_smul hr.ne'

theorem remote (f : Compact (outside v R)) {x : Point 2}
    (hx : x ∈ tsupport ⇑(pull m R v f.val)) : 1 < ‖x‖ := by
  suffices h : tsupport ⇑(pull m R v f.val) ⊆ {x | 2 ≤ ‖x‖} from one_lt_two.trans_le (h hx)
  refine closure_minimal ?_ (isClosed_le continuous_const continuous_norm)
  intro y hy
  have hz : ratio m R • y + embed v ∈ outside v R := by
    by_contra h
    exact hy ((pull_apply _ _).trans (f.property.2 _ h))
  have hm : (1:ℝ) ≤ width m := Nat.one_le_cast.mpr (width_pos _)
  have hr : 0 < (width R:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have h₁ : 0 ≤ ratio m R := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hr.le
  have h₂ : ratio m R ≤ width R := mul_le_of_le_one_left hr.le (inv_le_one_of_one_le₀ hm)
  change 2*(width R:ℝ) ≤ ‖ratio m R • y + embed v - embed v‖ at hz
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg h₁] at hz
  exact le_of_mul_le_mul_right (hz.trans
    ((mul_le_mul_of_nonneg_right h₂ (norm_nonneg y)).trans_eq (mul_comm _ _))) hr

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! Read an arbitrary compact exterior test from the reflected
probe coordinates. The vector test is split into exactly two
scalar components before Kelvin reflection. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Selection.Letter.Packet.Field.Annulus (move_add move_zero)
open QFTInfra.Foundation (Point)
open Recovery.Smooth.Exterior (information)
open Recovery.Smooth.Exterior.Ball (Compact)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)

namespace Inversion


open UniqueCFT.Kelvin (Good)
open Selection.Letter.Packet.Sensor (D)

theorem good (m : ℕ) (f : Compact (outside v R)) (i : Fin 2) :
    Good (projectTest (N := 2) i (pull m R v f.val)) := by
  refine ⟨hasCompactSupport_projectTest (compact f m) _,fun h => ?_⟩
  have he := remote f (tsupport_projectTest_subset (N := 2) i _ h)
  rw [norm_zero] at he
  exact zero_lt_one.not_gt he

def probe (Δ : ℝ) (m : ℕ) (f : Compact (outside v R)) (i : Fin 2) : Probe :=
  ⟨i,kelvin Δ (projectTest (N := 2) i (pull m R v f.val)),(kelvin_acts Δ).good (good m f i),by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (kelvin_acts Δ).support (good m f i) hy
    have hr := (remote f (tsupport_projectTest_subset (N := 2) i _ hx)).trans_le (Collision.norm_le_radius x)
    rw [show Critical.Interaction.radius (UniqueCFT.Kelvin.inv x) =
      (Critical.Interaction.radius x)⁻¹ from UniqueCFT.Kelvin.radius_inv ((good m f i).nonzero hx)]
    exact inv_lt_one_of_one_lt₀ hr⟩

def amount (Δ : ℝ) (m : ℕ) := (width m:ℝ)^3 / (width m:ℝ)^Δ

def decode (Δ : ℝ) (m R : ℕ) (v : Site) (y : Probe → ℝ) (f : Compact (outside v R)) :=
  (amount Δ m)⁻¹ * (amount Δ R * ∑ i, y (probe Δ m f i))

theorem measurable_decode (Δ : ℝ) (m R : ℕ) (v : Site) :
    Measurable (decode Δ m R v) :=
  Measurable.of_eval fun f => ((measurable_fun_sum univ
    fun i _ => measurable_pi_apply (probe Δ m f i)).const_mul _).const_mul _

theorem decode_field (ω : Field 2) (f : Compact (outside v R)) :
    decode Δ m R v (Reference.Reflection.read (reflectedAt Δ) ω) f =
      shrink Δ m (Selection.Letter.Packet.Field.Annulus.move (-embed (width m • v)) (D Δ R ω)) f.val := by
  have he (i) : reflectedAt Δ (probe Δ m f i) =
      componentTest (N := 2) i (projectTest (N := 2) i (pull m R v f.val)) :=
    congrArg (componentTest (N := 2) i) ((kelvin_acts Δ).twice (good m f i))
  unfold decode Reference.Reflection.read
  simp only [he,← map_sum]
  exact congrArg (fun u => (amount Δ m)⁻¹ * (amount Δ R * ω u))
    (sum_component_project (pull m R v f.val))

theorem decode_center (ω : Field 2) :
    decode Δ m R v (Reference.Reflection.read (reflectedAt Δ) (center Δ m R v ω)) =
      Recovery.Smooth.Exterior.Ball.read (outside v R) (shrink Δ m ω) := by
  funext f
  rw [decode_field,center,Function.comp_apply,Joining.Experiment.Reading.restore,move_add,
    neg_add_cancel,move_zero]
  rfl

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
