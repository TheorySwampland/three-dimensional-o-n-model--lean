module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.SampleShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch.Layer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A fixed multiple of the screening radius contains both report
supports. The discarded layer can then be thinned independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Finset Set MeasureTheory Real StatisticalMechanics PhaseDiagram.Pressure
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Plane (place)
open NonGaussian (betaChi boxSum)
open Critical (slidingConstant)
open Window.Ramp (Panel)
open Recovery.Block
open Recovery.Block.Screen (region)

open scoped Classical

theorem fixed_screen_box {F : Set ℂ} (hF : Sweep.Window F) {J : ℕ} (hJ : 0 < J) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℝ), (J:ℝ) ≤ N → ∀ ω : Circle × ℂ, ω.2 ∈ cell →
      ∀ {A : Set ℂ}, A ⊆ F →
      region ((sites ω (magnify N A)).image place) (800*⌊N/(J:ℝ)⌋₊) ⊆
        move 0 (box (C*⌊N/(J:ℝ)⌋₊)) := by
  obtain ⟨R,hR⟩ := sample_shell_extent hF
  obtain ⟨M,hM⟩ := exists_nat_ge (max R 0 + 2)
  let C := M*(2*J)+800
  refine ⟨C,by unfold C; omega,fun N hN ω hω A hAF => ?_⟩
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have hN' : 0 < N := hJ'.trans_le hN
  let r := ⌊N/(J:ℝ)⌋₊
  let n := (2*J)*r
  have hr : 1 ≤ r := Nat.floor_pos.mpr ((one_le_div hJ').mpr hN)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hNn : N ≤ n := by
    have hh := (div_lt_iff₀ hJ').mp (Nat.lt_floor_add_one (N/(J:ℝ)))
    have h' := mul_le_mul_of_nonneg_right hr' hJ'.le
    change N ≤ (((2*J)*r : ℕ):ℝ)
    push_cast
    linarith only [hh,h']
  have hsize : N*R+2 ≤ (M*n:ℕ) := by
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left R 0) hN'.le
    have h₂ := mul_le_mul_of_nonneg_left hM hN'.le
    have h₃ := mul_le_mul_of_nonneg_right hNn (show 0 ≤ (M:ℝ) from Nat.cast_nonneg _)
    have h₄ : (1:ℝ) ≤ N := (Nat.one_le_cast.mpr hJ).trans hN
    linarith only [h₁,h₂,h₃,h₄]
  have hsub : sites ω (magnify N A) ⊆ sites ω (magnify N F) :=
    sites_mono (hF.magnify hN').bounded (Set.image_mono hAF) ω
  intro x hx
  obtain ⟨a,ha,hax⟩ := mem_biUnion.mp hx
  have ha₀ : a ∈ (sites ω (magnify N F)).image place := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem place (hsub hb)
  have ha' := hR ω hω N hN' (M*n) hsize ha₀
  exact Cover.add ha' hax (by
    change M*n+800*r ≤ C*r
    unfold n C
    simp only [Nat.add_mul,Nat.mul_assoc,le_rfl])

private theorem larger_box {R : ℕ} : move (0 : Site) (box R) ⊆ move 0 (box (7*R)) := by
  intro x hx
  exact Cover.add hx (show x ∈ move x (box 0) from Cover.mem_cube.mpr (fun _ => by simp)) (by omega)

theorem report_precision {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {r C : ℕ} (hr : 0 < r) (hC : 1 ≤ C)
    {V : Finset Site} (hV : V ⊆ move 0 (box (C*r))) {H : ℝ} (hH : 0 ≤ H)
    {Y W : Panel} (hY : Y.Fits V H) (hW : W.Fits V H) :
    Y.Fits (move 0 (box (7*(C*r)))) H ∧ W.Fits (move 0 (box (7*(C*r)))) H ∧
      H / boxSum ν r ≤ (H * (slidingConstant * (C:ℝ)^2)) / boxSum ν (C*r) := by
  have hfit := hV.trans larger_box
  exact ⟨⟨hY.1.trans hfit,hY.2⟩,⟨hW.1.trans hfit,hW.2⟩,
    Recovery.Relay.Screen.precision hν hH hr hC le_rfl⟩

theorem thin_report_volume {R : ℕ} (hR : 1 ≤ R) {V : Finset Site} (hV : V ⊆ move 0 (box R))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((V.filter (fun x => |(x 0:ℝ)| ≤ ε*R)).card:ℝ) ≤ 289*(2*ε+1/(R:ℝ))*(R:ℝ)^3 :=
  Recovery.Relay.Touch.layer_card hR hε ((Finset.filter_subset _ _).trans (hV.trans larger_box))
    (fun _ hx => (Finset.mem_filter.mp hx).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
