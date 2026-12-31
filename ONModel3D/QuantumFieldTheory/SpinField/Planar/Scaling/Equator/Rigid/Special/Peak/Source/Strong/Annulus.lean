module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Normalized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place a discrete screen in a physical ball. Its inner radius
may grow with the prescribed observation window, while its price
uses only the ratio of the two radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Equator.Quiet.Profile
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Stress.Fixed.Gap.Report (unit unit_pos)
open StatisticalMechanics
open scoped Topology
open scoped Classical

structure Placement (F : Frame) (A R b C : ℝ) (m : ℕ) (f : Point 2 → ℝ) : Prop where
  smooth : 0 < F.ρ
  fine : F.ρ + exp (-F.t) ≤ 2
  placed : ∃ k n : ℕ, A*exp F.t ≤ k ∧ (n:ℝ) ≤ 4*R*A*exp F.t ∧
    ∀ᶠ Ω : Finset Site in atTop, Shield.Screened Ω (F.site f) k n (C/R^m)
  strength : ∀ y, ‖y‖ ≤ 6*R*A → b ≤ f y

def Screens (u : Ultrafilter ℕ) (F : ℕ → Frame) (b : ℝ) :=
  ∀ m : ℕ, ∃ C > (0:ℝ), ∃ R₀ ≥ (1:ℝ), ∀ R ≥ R₀, ∀ A ≥ (1:ℝ), ∀ᶠ i in u,
    ∀ {B : ℝ} {f : Point 2 → ℝ}, PositiveSource f B → (∀ y, ‖y‖ ≤ 6*R*A → b ≤ f y) →
      Placement (F i) A R b C m f

variable {F : Frame} {A R b B : ℝ} {f : Point 2 → ℝ} {n : ℕ}

theorem site_floor (hρ : 0 < F.ρ) (ht : F.ρ + exp (-F.t) ≤ 2)
    (hf : PositiveSource f B) (hl : ∀ y, ‖y‖ ≤ 6*R*A → b ≤ f y)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (hn : (n:ℝ) ≤ 4*R*A*exp F.t)
    {z : Site} (hz : z ∈ box n) : b*F.cellUnit ≤ F.site f z := by
  refine Frame.le_site hρ hf.integrable fun y hy => hl y ?_
  have hp : ‖F.position z‖ ≤ 4*R*A := by
    rw [Frame.position_norm,div_le_iff₀ (exp_pos _)]
    exact (mem_box_norm.mp hz).trans hn
  have hh := dist_triangle y (F.position z) 0
  rw [dist_zero_right,dist_zero_right,dist_comm y] at hh
  linarith only [hh,hp,ht,hy,one_le_mul_of_one_le_of_one_le hR hA]

theorem outer_size (hR : 1 ≤ R) (hA : 1 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    ((⌈R⌉₊ * ⌈A*exp t⌉₊ : ℕ) : ℝ) ≤ 4*R*A*exp t := by
  have hr := zero_le_one.trans hR
  have ha := one_le_mul_of_one_le_of_one_le hA (one_le_exp ht)
  rw [Nat.cast_mul]
  refine (mul_le_mul (show (⌈R⌉₊:ℝ) ≤ 2*R by linarith only [Nat.ceil_lt_add_one hr,hR])
    (show (⌈A*exp t⌉₊:ℝ) ≤ 2*(A*exp t) by
      linarith only [Nat.ceil_lt_add_one (zero_le_one.trans ha),ha])
    (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem screened_mono {Ω : Finset Site} {g : Site → ℝ} {k : ℕ} {c d : ℝ}
    (h : Shield.Screened Ω g k n c) (hc : c ≤ d) : Shield.Screened Ω g k n d := by
  obtain ⟨h₀,i,hi,h₁⟩ := h
  refine ⟨fun X U hx v hv he => (h₀ X U hx v hv he).trans
    (mul_le_mul_of_nonneg_right hc hx.nonneg),i,hi,?_⟩
  intro X Y U V hx hy
  exact (h₁ X Y U V hx hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx.nonneg) hy.nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
