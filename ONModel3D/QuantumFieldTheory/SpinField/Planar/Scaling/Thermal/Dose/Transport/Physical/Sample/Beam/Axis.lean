module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Scale
import Mathlib.Tactic.FinCases

/-! The chart of the physical plane interchanges the first and
last coordinates and changes the sign of time. Moving the original
test by an even number of lattice sites gives the opposite time
translation in this chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics
open Stiffness.Markov (reindex)
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Strong.Mesh (field)
open Planar.Recovery.Plane.Embedding (translate_field shifting_eval)
open Selection.Network.Eliminate.Origin.Outside (turn turn_apply)
open Selection.Letter.Packet.Field.Annulus (move)
open Thermal.Exclusion.Wall (Observable)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Thermal.Exclusion.Detection.Positive.Cross.Phase (part part_le)
open Along (flight)
open Sample.Tilt (offset offset_limit)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {Z : Ξ → Field 2}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {M : FieldLaw 2} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {s w t Δ : ℝ} (h : Realizes ν S p u M) (hS : IsRawField S)

def axis : QFTInfra.Foundation.Point 2 ≃L[ℝ] QFTInfra.Foundation.Point 2 where
  toFun x := ![x 2,x 1,-x 0]
  invFun y := ![-y 2,y 1,y 0]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' s x := by funext i; fin_cases i <;> simp
  continuous_toFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  continuous_invFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

def upright : SpinTest 2 →L[ℝ] SpinTest 2 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ axis

def moment (s : ℝ) : QFTInfra.Foundation.Point 2 := Pi.single 0 (-s)
def delay (m : ℤ) : Site := Pi.single 0 (-(2*m))

def slot (g : SpinTest 2) (s : ℝ) :=
  (upright g).compSubConstCLM ℝ (moment s)

theorem slot_apply (g : SpinTest 2) (s : ℝ) (x : QFTInfra.Foundation.Point 2) :
    slot g s x = g (axis (x - moment s)) := rfl

theorem turn_move (m : ℤ) (σ : Ω) :
    flight 2 m (reindex (turn 0) σ) = reindex (turn 0) (shift (delay m) σ) := by
  funext x
  change σ (turn 0 (Pi.single 2 (2*m) + x)) = σ (delay m + turn 0 x)
  apply congrArg σ
  funext k
  fin_cases k <;> simp [delay,turn_apply,add_comm]

include hS in
theorem turned (z : Spacing → Spacing) (a : Spacing) (σ : Ω) (g : SpinTest 2) :
    field S z a (reindex (turn 0) σ) g = field S z a σ (upright g) := by
  have ht := ((lattice_scaled hS z) a).2
  refine (ht _ _).unique (((turn 0).hasSum_iff.mpr (ht σ (upright g))).congr_fun ?_)
  intro x
  have he : axis (fun j => a.val * (turn 0 x j : ℝ)) = fun j => a.val * (x j:ℝ) := by
    funext j
    fin_cases j <;> simp [axis,turn_apply]
  change _ = _ * ⟪g (axis (fun j => a.val * (turn 0 x j : ℝ))),(σ (turn 0 x)).val⟫_ℝ
  rw [he]
  rfl

include hS in
theorem shifted (z : Spacing → Spacing) (a : Spacing) (σ : Ω) (g : SpinTest 2) (m : ℤ) :
    field S z a (flight 2 m (reindex (turn 0) σ)) g =
      move (Planar.Recovery.location a (delay m)) (field S z a σ) (upright g) := by
  rw [turn_move,turned hS,translate_field hS]

theorem delay_limit (s : ℝ) :
    Tendsto (fun i => Planar.Recovery.location (Window.mesh h i) (delay (offset s (u i))))
      atTop (𝓝 (moment s)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  by_cases hj : j = 0
  · subst j
    have hh := (offset_limit h.strict.tendsto_atTop s).neg
    rw [moment,Pi.single_eq_same]
    refine hh.congr fun i => ?_
    change _ = Tilt.spacing (u i) * ((delay (offset s (u i)) 0):ℝ)
    rw [delay,Pi.single_eq_same]
    push_cast
    ring
  simp only [Planar.Recovery.location,delay,moment,Pi.single_eq_of_ne hj,Int.cast_zero,mul_zero]
  exact tendsto_const_nhds

open Equator.Quiet.Level.Disk (scaleTest scaleTest_apply)

theorem slot_scale (g : SpinTest 2) (s Δ : ℝ) {r : ℝ} (hr : 0 < r) :
    scaleTest Δ hr (slot g s) = slot (scaleTest Δ hr g) (r*s) := by
  have he : r⁻¹ • moment (r*s) = moment s := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp [moment,hr.ne']
    simp [moment,hj]
  refine SchwartzMap.ext fun x => ?_
  rw [scaleTest_apply,slot_apply,slot_apply,scaleTest_apply,← map_smul axis,smul_sub,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam
end
