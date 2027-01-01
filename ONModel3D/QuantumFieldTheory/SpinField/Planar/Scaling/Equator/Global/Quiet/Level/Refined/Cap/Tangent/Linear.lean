module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extend the vanishing result from normalized orthogonal perturbations to all common tangents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent


open Filter MeasureTheory Set Real Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Corner.Mix (Admissible Together)
open Cap.Local (Ladder response)
open Cap.Window (head front rear)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x y z w Ω : H} {P Q R B : VonNeumannAlgebra H} {t s b i o : ℝ}
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ}

local notation "Rate" => Corner.Approx.Rate

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s
local notation "I" => W (ball c i)
local notation "D" => W (ball c b)
local notation "O" => W (ball c o)
variable {κ δ : ℝ}

variable [TopologicalSpace.SeparableSpace H]

local notation "F" => delta W G.vacuum c b i o

theorem parallelogram (m : Refined.Surface.State G y s) (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (p : Pair W κ c b δ i o)
    (hx : Both I O x G.vacuum) (hz : Both I O z G.vacuum) :
    F (x+z) + F (x-z) = 2*F x + 2*F z := by
  have h := sum m hr hΩ p (hx.add hz) (hx.sub hz)
    (hx.smul (√2:ℂ)) (hz.smul (√2:ℂ)) (fun _ => Read.Mix.pair_sum _ _ _)
  rw [scale (sqrt_pos.mpr two_pos),scale (sqrt_pos.mpr two_pos),sq_sqrt zero_le_two] at h
  exact h

theorem midpoint (m : Refined.Surface.State G y s) (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (p : Pair W κ c b δ i o)
    (hx : Both I O x G.vacuum) (hz : Both I O z G.vacuum) :
    response F G.vacuum (x+z) + response F G.vacuum (x-z) =
      2 * response F G.vacuum x := by
  have hh := Both.vacuum I O hΩ
  have hp := parallelogram m hr hΩ p (hh.add hx) hz
  have hm := parallelogram m hr hΩ p (hh.sub hx) hz
  unfold response
  rw [← add_assoc,← sub_sub,show G.vacuum+(x-z) = G.vacuum+x-z by abel,
    show G.vacuum-(x-z) = G.vacuum-x+z by abel]
  linarith only [hp,hm]

theorem linear (m : Refined.Surface.State G y s) (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (p : Pair W κ c b δ i o)
    (hx : Both I O x G.vacuum) (hz : Both I O z G.vacuum) :
    response F G.vacuum (x+z) = response F G.vacuum x + response F G.vacuum z := by
  have hp := midpoint m hr hΩ p hx hz
  have hm := midpoint m hr hΩ p hz hx
  rw [add_comm z,← neg_sub x z,Row.neg] at hm
  linarith only [hp,hm]

theorem axis (m : Refined.Surface.State G y s) (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (p : Pair W κ c b δ i o)
    (a : ℂ) : response F G.vacuum (a • G.vacuum) = 0 := by
  have hh := Both.vacuum I O hΩ
  have hv : F G.vacuum = 0 := by
    unfold delta front rear
    rw [Head.vacuum hΩ,Head.vacuum hΩ,sub_self]
  have he (z : ℂ) : F (z • G.vacuum) = 0 := by
    by_cases hz : z = 0
    · rw [hz,zero_smul]
      have hl := parallelogram m hr hΩ p hh hh
      rw [sub_self,← two_smul ℂ,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
        scale (by norm_num : (0:ℝ) < 2)] at hl
      linarith only [hl,hv]
    have hm : ∀ A : H →L[ℂ] H,
        expect (z • G.vacuum) A + expect G.vacuum A =
        expect ((‖z‖:ℂ) • G.vacuum) A + expect G.vacuum A := by
      intro A
      rw [Read.Mix.expect_smul,expect_apply,map_smul,inner_smul_left,inner_smul_right,
        ← mul_assoc,Complex.conj_mul',expect_apply]
    have he := add_right_cancel (sum m hr hΩ p (hh.smul z) hh (hh.smul _) hh hm)
    rw [he,scale (norm_pos_iff.mpr hz),hv,mul_zero]
  unfold response
  rw [show G.vacuum+a • G.vacuum = (1+a) • G.vacuum by rw [add_smul,one_smul],
    show G.vacuum-a • G.vacuum = (1-a) • G.vacuum by rw [sub_smul,one_smul],he,he]
  ring

theorem vanish (m : Refined.Surface.State G y s) (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (p : Pair W κ c b δ i o)
    (hx : Both I O x G.vacuum) : response F G.vacuum x = 0 := by
  let a := ⟪G.vacuum,x⟫_ℂ
  have h₁ := (Both.vacuum I O hΩ).smul a
  have he : ⟪G.vacuum,x - a • G.vacuum⟫_ℂ = 0 := by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hΩ]
    simp [a]
  have hm := linear m hr hΩ p (hx.sub h₁) h₁
  rwa [sub_add_cancel,centered m hr hΩ p (hx.sub h₁) he,axis m hr hΩ p,add_zero] at hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent
end
