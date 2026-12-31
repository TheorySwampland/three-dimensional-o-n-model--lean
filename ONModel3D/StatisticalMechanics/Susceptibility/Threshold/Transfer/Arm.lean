module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Leg
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Both choices of magnetic insertion have a prediction on the same
intermediate sphere. The antisymmetric combination preserves the common
fourth moment bound by the triangle inequality. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open Filter MeasureTheory Synchronous Projection QuantumFieldTheory.SpinField PhaseDiagram
open Planar.Scaling.Thermal
open Pairing (arm leg)
open Determinant (predict)
open Direction (moment)
open NonGaussian (betaChi)
open scoped ENNReal

private theorem half_sub (β : ℝ) (A : Finset Site) (V W : Reading) :
    predict β A ((1/2:ℝ) • (V-W)) = (1/2:ℝ) • (predict β A V - predict β A W) := by
  ext σ
  change E (updateLaw β A σ) ((1/2:ℝ) • (V-W)) =
    (1/2:ℝ) • (E (updateLaw β A σ) V - E (updateLaw β A σ) W)
  rw [map_smul,map_sub]

private theorem half_bound (μ : State) (V W : Reading) {C : ℝ} {S : Set Site}
    (hv : DependsOn V S ∧ moment μ 4 V ≤ C) (hw : DependsOn W S ∧ moment μ 4 W ≤ C) :
    DependsOn ((1/2:ℝ) • (V-W) : Reading) S ∧ moment μ 4 ((1/2:ℝ) • (V-W)) ≤ C := by
  constructor
  · intro σ τ h
    simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,hv.1 h,hw.1 h]
  rw [one_div,Reverse.moment_div _ _ _ (by norm_num : (0:ℝ) ≤ 2),div_le_iff₀ (by norm_num),
    mul_two]
  have hi : MemLp V 4 μ.toMeasure :=
    V.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact (lpNorm_sub_le (g := W) hi (by norm_num)).trans (add_le_add hv.2 hw.2)

variable {ι : Type*} {p : Filter ι} {s : ι → ℕ} {X : ι → Reading} {M c : ℝ}

section
variable {β : ℝ}
local notation "ν" => XY.freeState β

theorem support_fourth_at (hν : Detect.Row β ν) (ha : Determinant.AxialPower β)
    (hs : Tendsto s p atTop)
    (hx : ∀ᶠ i in p, DependsOn (X i) (box (s i/8) : Set Site))
    (hX : ∀ᶠ i in p, moment ν 8 (predict β (box (s i/4-1)) (X i - c • 1)) ≤ M)
    (j : Fin 3) (b : Bool) (k : Fin 2) :
    let Y i := predict β (Bond.ball (3*s i)) (arm ν (X i) j (s i) b c k)
    (∀ᶠ i in p, DependsOn (Y i) (Bond.ball (4*s i) : Set Site)) ∧
      ∃ C : ℝ, ∀ᶠ i in p, (∫ σ, Y i σ ^ 4 ∂(ν).toMeasure) ≤ C := by
  intro Y
  obtain ⟨C,_,h⟩ := leg_fourth_at hν ha (max M 1) (zero_lt_one.trans_le (le_max_right ..))
  suffices hh : ∀ᶠ i in p, DependsOn (Y i) (Bond.ball (4*s i) : Set Site) ∧ moment ν 4 (Y i) ≤ C by
    refine ⟨hh.mono fun _ hi => hi.1, C^4,?_⟩
    filter_upwards [hh] with i hi
    have he := Reverse.moment_pow ν (Y i) (by decide : 0 < 4)
    simp only [Nat.cast_ofNat,Even.pow_abs (by decide : Even 4)] at he
    exact he.symm.trans_le (pow_le_pow_left₀ ENNReal.toReal_nonneg hi.2 _)
  filter_upwards [hs.eventually h,hs.eventually_ge_atTop 8,hx,hX] with i hi hi' h₁ h₂
  let Z := X i - c • (1 : Reading)
  have hz : DependsOn Z (box (s i/8) : Set Site) := by
    intro σ τ he
    simp only [Z,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,h₁ he]
  let V (v : Site) := predict β (Bond.ball (3*s i)) (Z * leg ν (s i) v k)
  have hv (v : Site) (he : ‖v‖ = (s i:ℝ)) :
      DependsOn (V v) (Bond.ball (4*s i) : Set Site) ∧ moment ν 4 (V v) ≤ C :=
    ⟨product_support hi' he hz,hi Z v k he hz (h₂.trans (le_max_left ..))⟩
  let u : Site := Pi.single j (s i:ℤ)
  have hu : ‖u‖ = (s i:ℝ) := by simp only [u,Pi.norm_single,Int.norm_natCast]
  cases b
  · exact hv u hu
  simp only [Y,arm,ite_true,mul_smul_comm,mul_sub,half_sub]
  exact half_bound ν (V u) (V (-u)) (hv u hu) (hv (-u) (by rw [norm_neg,hu]))

end

local notation "ν" => XY.freeState betaChi

theorem support_fourth (hs : Tendsto s p atTop)
    (hx : ∀ᶠ i in p, DependsOn (X i) (box (s i/8) : Set Site))
    (hX : ∀ᶠ i in p, moment ν 8 (predict betaChi (box (s i/4-1)) (X i - c • 1)) ≤ M)
    (j : Fin 3) (b : Bool) (k : Fin 2) :
    let Y i := predict betaChi (Bond.ball (3*s i)) (arm ν (X i) j (s i) b c k)
    (∀ᶠ i in p, DependsOn (Y i) (Bond.ball (4*s i) : Set Site)) ∧
      ∃ C : ℝ, ∀ᶠ i in p, (∫ σ, Y i σ ^ 4 ∂(ν).toMeasure) ≤ C :=
  support_fourth_at Moment.Leg.critical Determinant.axial_power hs hx hX j b k

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
