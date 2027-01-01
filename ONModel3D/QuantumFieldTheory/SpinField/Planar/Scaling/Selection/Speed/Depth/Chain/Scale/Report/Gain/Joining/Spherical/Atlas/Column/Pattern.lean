module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Limit
import Mathlib.Tactic.Linarith

/-! Regular words may be perturbed independently at each leg.
Their retained readings are continuous on this open set although
the graph point masses need not be continuous in total variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius


def object (a : Fin n → Fin 2) (x : Fin n → Point 2) : Flow.Pattern := ⟨n,x,a⟩

def regular (x : Fin n → Point 2) : Prop :=
  (∀ i, x i ∈ Mobius.Inner 0 1) ∧ (∀ i, ‖x i‖ + X.F.protect * X.F.ends.unit.val < u) ∧
  (∀ i j, i ≠ j → 2 * (X.F.protect * X.F.ends.unit.val) < R (x i - x j))

theorem regular_near {x : Fin n → Point 2} (hx : regular X x) :
    ∀ᶠ y in 𝓝 x, regular X y := by
  have hi (i : Fin n) : ∀ᶠ y in 𝓝 x, y i ∈ Mobius.Inner 0 1 :=
    (continuous_apply i).tendsto x (Graph.open_inner.mem_nhds (hx.1 i))
  have hu (i : Fin n) : ∀ᶠ y in 𝓝 x,
      ‖y i‖ + X.F.protect * X.F.ends.unit.val < u :=
    ((continuous_apply i).norm.add continuous_const).continuousAt.eventually_lt_const (hx.2.1 i)
  have hc (i j : Fin n) : ∀ᶠ y in 𝓝 x,
      i ≠ j → 2 * (X.F.protect * X.F.ends.unit.val) < R (y i - y j) := by
    by_cases h : i = j
    · exact .of_forall fun _ h' => (h' h).elim
    have he : Continuous (fun y : Fin n → Point 2 => R (y i - y j)) :=
      continuous_radius.comp ((continuous_apply i).sub (continuous_apply j))
    exact (he.continuousAt.eventually_const_lt (hx.2.2 i j h)).mono fun _ t _ => t
  exact (eventually_all.mpr hi).and ((eventually_all.mpr hu).and
    (eventually_all.mpr fun i => eventually_all.mpr (hc i)))

theorem distinct {x : Fin n → Point 2} (hx : regular X x) : Function.Injective x := by
  intro i j hij
  by_contra h
  have ht := hx.2.2 i j h
  rw [hij,sub_self,Mobius.Table.radius_zero] at ht
  have hp := X.h.fit.one
  have hu : 0 < X.F.ends.unit.val := X.F.ends.unit.property
  linarith only [ht,mul_pos (zero_lt_one.trans_le hp) hu]

def vector (a : Fin n → Fin 2) (x : Fin n → Point 2) : L :=
  X.m.π (state K Δ ((object a x).product Δ X.F.ends.unit))

theorem product_limit (a : Fin n → Fin 2) (x : Fin n → Point 2) (hx : regular X x) :
    Converges (𝓝 x) (fun y => (object a y).product Δ X.F.ends.unit)
      ((object a x).product Δ X.F.ends.unit) (Mobius.Inner 0 1) := by
  let b := (X.F.ends.unit.val ^ Δ)^n
  have he (y : Fin n → Point 2) : (object a y).product Δ X.F.ends.unit = b • monic a y := by
    have hh := (object a y).strip Δ X.F.ends.unit
    change b⁻¹ • (object a y).product Δ X.F.ends.unit = monic a y at hh
    have hb : 0 < b := pow_pos (Real.rpow_pos_of_pos X.F.ends.unit.property _) _
    rw [← hh,smul_inv_smul₀ hb.ne']
  refine ⟨Unit,inferInstance,fun _ => n,fun _ => a,fun _ _ => b,fun _ => b,
    fun y _ => y,fun _ => x,fun y => ?_,?_,fun _ => tendsto_const_nhds,fun _ => tendsto_id,
    fun _ => distinct X hx,fun _ => hx.1⟩
  · simpa using he y
  simpa using he x

theorem vector_continuous (a : Fin n → Fin 2) {x : Fin n → Point 2} (hx : regular X x) :
    ContinuousAt (vector X a) x :=
  (X.m.π.continuous.tendsto _).comp (Graph.state_limit X.valid.geometry (product_limit X a x hx))

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
