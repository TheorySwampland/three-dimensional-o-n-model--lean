module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Enlarge.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Change

/-! The direct change of radius for a field test, with no hypotheses at intermediate radii. This includes finite boxes with an exterior identification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Weak Critical NonGaussian NonGaussian.Bridge Arrival StatisticalMechanics.PhaseDiagram
open Current.Twist.Row.Jump (mean)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N l i j n : ℕ}
    {G : Bridge.Graph I E} {π : ↥(box N) → I} {S : Finset I} {β K U : ℝ}

theorem Test.change (h : Test G π S β K l (2^i)) (hb : β ∈ Set.Ioc 0 betaChi)
    (hK : 0 ≤ K) (hU : 0 ≤ U) (hl : 4 ≤ l) (hn : 1 ≤ n) (ht : n*(4*2^i) ≤ 2^j)
    (hs : slidingConstant * (2:ℝ)^i ≤ (2:ℝ)^j)
    (hu : 343 * K * X β (2^j) ≤ U * n * X β (2^i)) :
    Test G π S β U l (2^j) := by
  have hi : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have hr := (Nat.le_mul_of_pos_left _ hn).trans ht
  have h₁ : level β (2^j) ≤ level β (2^i) := by
    simpa only [one_mul] using level_slide (H := 1) hb hi (show 2^i ≤ (2:ℕ)^j by omega)
      (by simpa only [one_pow,one_mul,Nat.cast_pow,Nat.cast_two] using hs)
  have h₂ : K * (((box (3*2^j)).card:ℝ) * level β (2^j)^2) ≤
      U * n * (((box (2^i)).card:ℝ) * level β (2^i)^2) := by
    rw [level_sq hb,level_sq hb]
    exact (mul_le_mul_of_nonneg_left (Packing.large hb j) hK).trans
      (le_trans (le_of_eq (by ring)) (hu.trans
        (mul_le_mul_of_nonneg_left (Packing.small hb i) (by positivity))))
  intro w p hp q hq hQ hc a ha u h₀ v hv hV f hf hf' hcap
  let P := (reach (ghost G S h₀) (Source.table q v) (some a) none
    (Source.physical (fun x => p x ∈ box (2^j)))).toReal
  let F := mean G q (π ∘ place N w) (box (3*2^j)) a
  have hF : 0 ≤ F := div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..)
    (Nat.cast_nonneg _)
  have h₃ := level_pos hb hi
  have h₄ : 0 < ((box (2^i)).card:ℝ) := by rw [Pressure.box_card]; positivity
  have he := Enlarge.step h hK hl hi hr ht hp hq hQ hc ha h₀ hv hV hf
    (hf'.trans (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _))) hcap
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*((box (2^i)).card:ℝ)*level β (2^i)^2 by positivity)
  calc
    _ = ((n:ℝ) * (((box (2^i)).card:ℝ) * P) * level β (2^i)^2) * level β (2^j)^2 := by
      unfold P
      ring
    _ ≤ (K * (((box (3*2^j)).card:ℝ) * F) * f) * level β (2^j)^2 :=
      mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = (K * (((box (3*2^j)).card:ℝ) * level β (2^j)^2)) * (F*f) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hF hf.le)).trans_eq (by unfold F; ring)

theorem Test.enlarge (h : Test G π S β K l (2^i)) (hb : β ∈ Set.Ioc 0 betaChi)
    (hK : 0 ≤ K) (hl : 4 ≤ l) (hij : i+2 ≤ j)
    (hs : slidingConstant * (2:ℝ)^i ≤ (2:ℝ)^j) :
    Test G π S β (1372*K*((2:ℝ)^i/2^j)*(X β (2^j) / X β (2^i))) l (2^j) := by
  have hi := positive hb (2^i)
  have hj := positive hb (2^j)
  let n := (2:ℕ)^(j-(i+2))
  have he : n*(4*2^i) = 2^j := by
    unfold n
    rw [show (4:ℕ) = 2^2 by decide,← pow_add,← pow_add,add_comm 2 i,Nat.sub_add_cancel hij]
  refine h.change hb hK (by positivity) hl (show 1 ≤ n from one_le_pow₀ one_le_two) he.le hs ?_
  have hr : (n:ℝ)*(4*2^i) = 2^j := by exact_mod_cast he
  apply le_of_eq
  field_simp
  linarith only [congrArg (fun x => x * K) hr]

theorem Uniform.enlarge {hβ : 0 ≤ β} (h : Uniform hβ K N l (2^i))
    (hb : β ∈ Set.Ioc 0 betaChi) (hK : 0 ≤ K) (hl : 4 ≤ l) (hij : i+2 ≤ j)
    (hs : slidingConstant * (2:ℝ)^i ≤ (2:ℝ)^j) :
    Uniform hβ (1372*K*((2:ℝ)^i/2^j)*(X β (2^j) / X β (2^i))) N l (2^j) :=
  ⟨fun S => (h.ordinary S).enlarge hb hK hl hij hs,
    fun R hR S => (h.identified R hR S).enlarge hb hK hl hij hs⟩

theorem Uniform.compare {hβ : 0 ≤ β} {C : ℝ} (h : Uniform hβ K N l (2^i))
    (hb : β ∈ Set.Ioc 0 betaChi) (hK : 0 ≤ K) (hl : 4 ≤ l) (hij : i+2 ≤ j)
    (hs : slidingConstant * (2:ℝ)^i ≤ (2:ℝ)^j)
    (hQ : quotient β (2^j) ≤ C * quotient β (2^i)) :
    Uniform hβ (1372*K*C) N l (2^j) := by
  have hq : 0 < quotient β (2^i) := div_pos (positive hb _) (by positivity)
  have hi := positive hb (2^i)
  have he : (2:ℝ)^i / 2^j * (X β (2^j) / X β (2^i)) =
      quotient β (2^j) / quotient β (2^i) := by
    unfold quotient
    push_cast
    field_simp
  refine (h.enlarge hb hK hl hij hs).mono ?_
  rw [mul_assoc,he]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hq).mpr hQ) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
