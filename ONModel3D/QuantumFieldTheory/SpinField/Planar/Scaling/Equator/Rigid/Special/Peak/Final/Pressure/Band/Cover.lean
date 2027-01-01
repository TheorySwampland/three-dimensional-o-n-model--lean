module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Band.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The screened finite cap agrees with the physical source on the central positive ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source (quadratic quadratic_nonneg)
open Equator.Quiet.Profile.Insertion (cut_mem cut_compact cut_one cut_zero cut_smooth)
open Source.Motion (quadratic_norm)
open Optics (Constants)
variable {R T j e σ : ℝ}
variable {w : Window}
variable {η J : ℝ}
open Single (Station reach fixed singleCost Regular)
variable {s : Schedule F.ν B} {n m k : ℕ} {Z E : ℝ} {v₀ : Point 2 → ℝ}
open Source.Strong (Placement)
open Source.Cloud (leg)
open StatisticalMechanics
variable {τ : ℝ}
variable {n₀ n₁ : ℕ} {X₁ : ℝ}
open Delay.Central (Floor Well)
variable {o : Scene hν hS hp} {R₀ : ℝ}

def Cover (F : Frame) (w : Window) (b C R₀ : ℝ) :=
  ∀ R ≥ R₀, ∀ A ≥ (1:ℝ), R*A ≤ w.f →
    ∀ B f, PositiveSource f B → (∀ y, ‖y‖ ≤ 6*R*A → b ≤ f y) →
      Placement F A R b C 4096 f

theorem Cover.caps (h : Cover F w b C R₀) (h₀ : 1 ≤ R₀)
    (hc : Optics.Constants F.ν B) (hf : Floor F.ν b) (ht : t ∈ Icc (0:ℝ) 1)
    (hw : 24*exp X₁ ≤ w.f) : Covers F t b C R₀ X₁ := by
  intro R hr σ hs hσ
  have hR := h₀.trans hr.1
  have he : 24*R ≤ w.f := by linarith only [hr.2,hw]
  have hp := cap_positive hc (show 0 < 6*R by linarith only [hR]) ht.1 hs.1
  refine h _ hr.1 _ le_rfl (by linarith only [hR,he]) _ _ hp fun y hy => ?_
  rw [mul_one] at hy
  rw [← cap_inside hR he _ hy,cap_eq]
  exact hf (F := F) rfl hR (le_refl 1)
    (by linarith only [hR,he]) ht hs.1 (by simpa using hσ) y (by simpa using hy)

theorem wide (n : ℕ) (hγ : 0 < γ) (hb : 2*γ < b) :
    ∀ᶠ M : ℝ in atTop, 0 ≤ 2*(γ*M) ∧ (n:ℝ)*log 2 ≤ 2*(γ*M) ∧
      24*exp (2*(γ*M)) ≤ exp (b*M) := by
  have hh := tendsto_id.const_mul_atTop (sub_pos.mpr hb)
  filter_upwards [(tendsto_id.const_mul_atTop hγ).eventually_ge_atTop ((n:ℝ)*log 2),
    (tendsto_exp_atTop.comp hh).eventually_ge_atTop 24,eventually_ge_atTop (0:ℝ)] with M hl hu hm
  change (n:ℝ)*log 2 ≤ γ*M at hl
  have hp := mul_nonneg hγ.le hm
  refine ⟨by positivity,by linarith only [hl,hp],?_⟩
  refine (mul_le_mul_of_nonneg_right (show 24 ≤ exp ((b-2*γ)*M) from hu)
    (exp_pos (2*(γ*M))).le).trans_eq ?_
  rw [← exp_add,show (b-2*γ)*M+2*(γ*M) = b*M by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
