module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Stability
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity

/-! Pair the scalar and magnetic insertions with an arbitrary observation
outside the sphere. A bounded exterior vector gives uniform bounds on
the point value and on the modulus of continuity of this pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open Filter Synchronous Projection QuantumFieldTheory.SpinField PhaseDiagram
open Planar.Scaling.Thermal
open Bond.Single (vector)
open Pairing (leg)
open Determinant (predict)
open Direction (moment)
open NonGaussian (betaChi)
open scoped ENNReal

def test (μ : State) (X OBS : Reading) : Reading →ₗ[ℝ] ℝ where
  toFun Z := E μ (X * Z * OBS)
  map_add' Z Y := by rw [mul_add,add_mul,map_add]
  map_smul' a Z := by rw [mul_smul_comm,smul_mul_assoc,map_smul]; rfl

theorem test_apply (μ : State) (X OBS Z : Reading) :
    test μ X OBS Z = ∫ σ, (X * Z) σ * OBS σ ∂μ.toMeasure := rfl

theorem test_le (μ : State) (X OBS Z : Reading) {r : ℝ}
    (h : DependsOn OBS (Bond.ball r : Set Site)ᶜ) :
    |test μ X OBS Z| ≤ D μ (X * Z) r * ‖vector μ OBS‖ :=
  E_le μ (X * Z) OBS h

variable {ι : Type*} {p : Filter ι} {s : ι → ℕ} {v : ι → Site}
  {X OBS : ι → Reading} {M : ℝ}

section
variable {β : ℝ}
local notation "ν" => XY.freeState β

theorem bounds_at (hν : Detect.Row β ν) (ha : Determinant.AxialPower β)
    (hs : Tendsto s p atTop) (hv : ∀ i, ‖v i‖ = (s i:ℝ))
    (hx : ∀ᶠ i in p, DependsOn (X i) (box (s i/8) : Set Site))
    (hX : ∀ᶠ i in p, moment ν 8 (predict β (box (s i/4-1)) (X i)) ≤ M)
    (hobs : ∀ᶠ i in p, DependsOn (OBS i) (Bond.ball (3*s i) : Set Site)ᶜ)
    (h2 : ∃ B : ℝ, ∀ᶠ i in p, ‖vector ν (OBS i)‖ ≤ B) :
    (∃ C : ℝ, ∀ᶠ i in p, ∀ w : Site, ‖w-v i‖ ≤ (s i:ℝ)/1024 →
      |test ν (X i) (OBS i) (leg ν (s i) w 0) - test ν (X i) (OBS i) (leg ν (s i) (v i) 0)| ≤
        C * (‖w-v i‖ / s i)) ∧
    (∃ C : ℝ, ∀ᶠ i in p, |test ν (X i) (OBS i) (leg ν (s i) (v i) 0)| ≤ C) := by
  obtain ⟨B,hB⟩ := h2
  have hp : 0 < max M 1 := zero_lt_one.trans_le (le_max_right ..)
  constructor
  · obtain ⟨C,hC,h⟩ := leg_motion_at hν ha _ hp
    refine ⟨C*B,?_⟩
    filter_upwards [hs.eventually h,hx,hX,hobs,hB] with i hi hi' hXi ho hb w hw
    have he := hi (X i) (v i) w 0 (3*s i) (hv i) hw le_rfl hi' (hXi.trans (le_max_left ..))
    rw [abs_sub_comm,← map_sub]
    exact (test_le ν _ _ _ ho).trans ((mul_le_mul he hb (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  · obtain ⟨C,hC,h⟩ := leg_fourth_at hν ha _ hp
    refine ⟨C*B,?_⟩
    filter_upwards [hs.eventually h,hx,hX,hobs,hB] with i hi hi' hXi ho hb
    have he := hi (X i) (v i) 0 (hv i) hi' (hXi.trans (le_max_left ..))
    refine (test_le ν _ _ _ ho).trans (mul_le_mul ?_ hb (norm_nonneg _) hC.le)
    rw [D_eq hν.gibbs]
    exact (Reverse.moment_mono _ _ (by norm_num : (2:ℝ≥0∞) ≤ 4)).trans he

end

local notation "ν" => XY.freeState betaChi

theorem bounds (hs : Tendsto s p atTop) (hv : ∀ i, ‖v i‖ = (s i:ℝ))
    (hx : ∀ᶠ i in p, DependsOn (X i) (box (s i/8) : Set Site))
    (hX : ∀ᶠ i in p, moment ν 8 (predict betaChi (box (s i/4-1)) (X i)) ≤ M)
    (hobs : ∀ᶠ i in p, DependsOn (OBS i) (Bond.ball (3*s i) : Set Site)ᶜ)
    (h2 : ∃ B : ℝ, ∀ᶠ i in p, ‖vector ν (OBS i)‖ ≤ B) :
    (∃ C : ℝ, ∀ᶠ i in p, ∀ w : Site, ‖w-v i‖ ≤ (s i:ℝ)/1024 →
      |test ν (X i) (OBS i) (leg ν (s i) w 0) - test ν (X i) (OBS i) (leg ν (s i) (v i) 0)| ≤
        C * (‖w-v i‖ / s i)) ∧
    (∃ C : ℝ, ∀ᶠ i in p, |test ν (X i) (OBS i) (leg ν (s i) (v i) 0)| ≤ C) :=
  bounds_at Moment.Leg.critical Determinant.axial_power hs hv hx hX hobs h2

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
