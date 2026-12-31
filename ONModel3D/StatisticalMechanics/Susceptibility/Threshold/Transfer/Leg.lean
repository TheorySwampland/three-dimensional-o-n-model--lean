module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Motion
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Price
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity

/-! The scalar insertion costs one eighth moment of its prediction.
After the product is projected, moving a magnetic point by a fraction
of the separation changes the vector by at most a constant times that
fraction. The intermediate prediction is bounded in fourth moment. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open Filter Synchronous Projection QuantumFieldTheory.SpinField PhaseDiagram
open Planar.Scaling.Thermal
open Pairing (leg)
open Determinant (predict)
open Direction (moment)
open NonGaussian (betaChi)

section
variable {β : ℝ}
local notation "ν" => XY.freeState β

theorem leg_motion_at (hν : Detect.Row β ν) (ha : Determinant.AxialPower β)
    (M : ℝ) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ (X : Reading) (v w : Site) (k : Fin 2) (R : ℝ),
      ‖v‖ = (s:ℝ) → ‖w-v‖ ≤ (s:ℝ)/1024 → 3*s ≤ R →
      DependsOn X (box (s/8) : Set Site) →
      moment ν 8 (predict β (box (s/4-1)) X) ≤ M →
      D ν (X * (leg ν s v k - leg ν s w k)) R ≤ C * (‖w-v‖ / s) := by
  obtain ⟨C,hC,h⟩ := spin_wall hν ha 4 1 (by decide)
  refine ⟨3*M*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 16] with s hs hs' X v w k R hv hw hR hx hX
  refine motion hν.gibbs hs' hv hw hR hC.le hx hX ?_
  intro u hu d
  simpa only [Step.move_difference,Step.difference_nil,spin_leg,List.length_cons,List.length_nil,
    zero_add,pow_one,Nat.cast_ofNat] using hs v k [d] le_rfl u hu

theorem leg_fourth_at (hν : Detect.Row β ν) (ha : Determinant.AxialPower β)
    (M : ℝ) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ (X : Reading) (v : Site) (k : Fin 2),
      ‖v‖ = (s:ℝ) → DependsOn X (box (s/8) : Set Site) →
      moment ν 8 (predict β (box (s/4-1)) X) ≤ M →
      moment ν 4 (predict β (Bond.ball (3*s)) (X * leg ν s v k)) ≤ C := by
  obtain ⟨C,hC,h⟩ := spin_wall hν ha 8 0 (by decide)
  refine ⟨M*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 8] with s hs hs' X v k hv hx hX
  refine product_fourth hν.gibbs hs' hv hx hX ?_
  simpa only [Step.difference_nil,spin_leg,List.length_nil,pow_zero,div_one,add_zero,
    Nat.cast_ofNat] using hs v k [] le_rfl 0 (Critical.mem_box_norm.mpr (by simp))

end

local notation "ν" => XY.freeState betaChi

theorem leg_motion (M : ℝ) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ (X : Reading) (v w : Site) (k : Fin 2) (R : ℝ),
      ‖v‖ = (s:ℝ) → ‖w-v‖ ≤ (s:ℝ)/1024 → 3*s ≤ R →
      DependsOn X (box (s/8) : Set Site) →
      moment ν 8 (predict betaChi (box (s/4-1)) X) ≤ M →
      D ν (X * (leg ν s v k - leg ν s w k)) R ≤ C * (‖w-v‖ / s) :=
  leg_motion_at Moment.Leg.critical Determinant.axial_power M hM

theorem leg_fourth (M : ℝ) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ (X : Reading) (v : Site) (k : Fin 2),
      ‖v‖ = (s:ℝ) → DependsOn X (box (s/8) : Set Site) →
      moment ν 8 (predict betaChi (box (s/4-1)) X) ≤ M →
      moment ν 4 (predict betaChi (Bond.ball (3*s)) (X * leg ν s v k)) ≤ C :=
  leg_fourth_at Moment.Leg.critical Determinant.axial_power M hM

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
