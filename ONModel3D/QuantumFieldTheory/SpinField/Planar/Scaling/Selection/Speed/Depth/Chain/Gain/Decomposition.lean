module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Primary
import Mathlib.Tactic.Ring

/-! Split the derivative of the full mean input into its radial
component and a remainder before applying the same parent projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {l m : ℕ}
    {z d M γ η : ℝ} {w : I → Site → ℝ} {X Y : I → Observable}
    {D : (I → ℝ) → (I → ℝ) →L[ℝ] ℝ}

omit [Fintype I] in
theorem collect_sub (l m : ℕ) (w : I → Site → ℝ) (z γ : ℝ) (X Y : I → Observable)
    (σ : Ω) :
    collect l m w z (fun a => X a - γ • Y a) σ =
      collect l m w z X σ - γ • collect l m w z Y σ := by
  funext a
  simp only [collect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cell, Function.comp_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem decompose (hY : ∀ a, Continuous (Y a)) (hD : Continuous D)
    (hZ : ∀ a, Continuous (X a - γ • Y a))
    (hγ : |γ| ≤ M*d) (hη : 0 ≤ η)
    (hr : projected (combine m l) (fun σ =>
      D (collect l m w z Y σ) (collect l m w z Y σ)) ≤ η)
    (hs : projected (combine m l) (fun σ =>
      D (collect l m w z Y σ) (collect l m w z (fun a => X a - γ • Y a) σ)) ≤ η*(M*d)) :
    projected (combine m l) (fun σ =>
      D (collect l m w z Y σ) (collect l m w z X σ)) ≤ η*(M+M)*d := by
  let A := collect l m w z Y
  let B := collect l m w z (fun a => X a - γ • Y a)
  let F : Observable := fun σ => D (A σ) (B σ)
  let G : Observable := fun σ => D (A σ) (A σ)
  have ha : Continuous A := collect_continuous hY
  have hb : Continuous B := collect_continuous hZ
  have hf : Continuous F := (hD.comp ha).clm_apply hb
  have hg : Continuous G := (hD.comp ha).clm_apply ha
  have he : (fun σ => D (collect l m w z Y σ) (collect l m w z X σ)) = F + γ • G := by
    funext σ
    simp only [F,G,A,B,Pi.add_apply,Pi.smul_apply,collect_sub,map_sub,map_smul,sub_add_cancel]
  rw [he]
  refine (projected_add _ hf (hg.const_smul γ)).trans ?_
  rw [projected_smul]
  refine (add_le_add hs ((mul_le_mul_of_nonneg_left hr (abs_nonneg γ)).trans
    (mul_le_mul_of_nonneg_right hγ hη))).trans_eq ?_
  ring

theorem weights {J : Type} [Fintype J] (f : I → RealTest) (u : J → RealTest) :
    ∃ W ≥ (0:ℝ), ∀ (m : ℕ) a i, i ∈ box m →
      |Mask.coefficient m f u a i| ≤ W / (width m:ℝ)^3 := by
  obtain ⟨W,hw⟩ := Stair.weights f u
  refine ⟨|W|,abs_nonneg _,fun m a i hi => ?_⟩
  refine (le_trans ?_ (hw m a i hi)).trans
    (div_le_div_of_nonneg_right (le_abs_self W) (by positivity))
  unfold Mask.coefficient Mask.weight
  split
  · rw [abs_zero]
    exact abs_nonneg _
  · exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
