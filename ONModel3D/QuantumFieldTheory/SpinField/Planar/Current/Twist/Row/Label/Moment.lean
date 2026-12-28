module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Mirrored
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.MirrorClock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Relative second moments of the occupation clock. On identifying
distant vertices a doubled free-state word supplies the separated
estimate. The order, subdivision, and all comparison constants are
chosen before the temperature, radius, and two weak endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian
open NonGaussian.Relative.Weak (State)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (axial)
open NonGaussian.NearLeg (width)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram
open Production (Mirrored Reflected)
open Jump (tile)

variable {ρ F K C : ℝ}

theorem copy_factory (hρ : 0 ≤ ρ) (hh : ρ < 3) (hK : 1 ≤ K) (hC : 1 ≤ C) (m : ℕ) :
    ∃ k : ℕ, 72 ≤ k ∧ ∃ Z ≥ (1:ℝ), ∃ E ≥ (1:ℝ), ∀ (β : Band) (t : ℕ)
      {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
      {G : NonGaussian.Bridge.Graph I J} {q : I → ℝ} {P : Site → I} {z : Site},
    Mirrored (XY.freeState β) G q P z t ρ K C →
      Factory (XY.freeState β) G q P z t m k ρ Z E := by
  obtain ⟨k,hk,E,hE,hword⟩ := Production.reflection m hC
  obtain ⟨Z₀,_,hz⟩ := Axis.uniform hρ hh
  let Z := max K Z₀
  have hZ : 1 ≤ Z := hK.trans (le_max_left ..)
  refine ⟨k,hk,Z,hZ,E,hE,?_⟩
  intro β t I J _ _ _ G q P z hi j s d l b g U R hs ht hd hl hg hu ha hb hw hr hrate hU h16
  let ν := XY.freeState (β:ℝ)
  have hν : Active ν := Active.band β
  have hw' := Ratio.Window.width_pos hν ρ j
  have hwide : Z * width ν ρ j ≤ b := by
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans hZ)
      (by norm_num : (1:ℝ) ≤ 9)) hw'.le).trans hw
  have hprice : K * width ν ρ j ≤ b :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) hw'.le).trans hwide
  have hh' : Guard ν m j s d l b g ρ Z₀ :=
    ⟨(Nat.mul_le_mul_right _ hk).trans hs,hd,hl,hg,hu,ha,hz β _ _,
      (mul_le_mul_of_nonneg_right (le_max_right ..) hw'.le).trans hwide⟩
  have hax : axial ν (2^j) ≤ Z*axial ν (2^j) :=
    le_mul_of_one_le_left (hν.axial_nonneg _) hZ
  have hp : Reflected ν (State.ofGraph G q P) (tile t z) m s (9*(b/9)) (Z*axial ν (2^j)) E :=
    hword hν (by positivity : 0 < (2:ℕ)^j) hs ht
      ((le_div_iff₀' (by norm_num : (0:ℝ)<9)).mpr hb) hax hi.copy
  rw [mul_div_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)] at hp
  have hb' := le_trans (mul_nonneg (zero_le_one.trans hZ) hw'.le) hwide
  exact ⟨hi.full,hh'.spacing,(hν.axial_pos _).trans_le hax,
    fun {_ _ _ _ _ _} => hh'.pinned hν hi (by omega) hprice hp hb' hax
      (zero_le_one.trans hE) hr hrate hU h16⟩

theorem uniform_copy (hρ : 2 ≤ ρ) (hh : ρ < 3) (hF : 1 ≤ F) (hK : 1 ≤ K)
    (hC : 1 ≤ C) : ∃ U > (0:ℝ), Production.MirrorClock ρ F K C U := by
  have hρ' := zero_le_two.trans hρ
  obtain ⟨m,ho,hm,h₁,h₂⟩ := choose_order hh
  obtain ⟨k,hk,Z,hZ,E,_,hf⟩ := copy_factory hρ' hh hK hC m
  obtain ⟨U,hU,hu⟩ := uniform_factory hρ' hh hF hk hZ E ho hm h₁ h₂
  refine ⟨U,hU,?_⟩
  intro β t ht hr I J _ _ _ G q P z hq hl hi
  exact hu β t ht hr hq hl (hf β t hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
