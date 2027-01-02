module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place both physical references, the common calibration ring and
the shifted child point on every retained section of the relay. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference Filter Finset Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point radius)
open Restore.Terminal (parent parent_height)
open scoped Classical Topology

variable {m N j n₀ : ℕ} {r τ ρ : Spacing} {p : Site}
local notation "b" => (width m:ℝ)
local notation "n" => Layout.height τ r
local notation "d" => Layout.diameter (inner ρ) τ r

structure Ready (m j n₀ : ℕ) (τ ρ r : Spacing) : Prop where
  child : Distance m j (Layout.height τ r)
  fine : n₀ ≤ Layout.height τ r
  parent : Distance m (j-1) (Layout.height τ (Restore.Terminal.parent m r))
  raised : n₀ ≤ Layout.height τ (Restore.Terminal.parent m r)
  room : TreeJet.Layout.Room m j (Layout.diameter (inner ρ) τ r)
  short : τ.val ≤ 1
  thin : ρ.val ≤ 1
  high : r.val ≤ (width m:ℝ)^j

theorem ready (hm : 1 < width m) (N n₀ : ℕ) (hτ : τ.val ≤ 1) (hρ : ρ.val ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∀ r : Spacing, (j:ℝ)^(4*N+8) ≤ r.val →
      r.val ≤ b^j → Ready m j n₀ τ ρ r := by
  let c := n₀ + 16*(width m*32)
  filter_upwards [eventually_ge_atTop (25*width m+1),wide N c τ,wide_parent N c m τ,
    wide_ring N (width m*32) τ (inner ρ)] with j hj h₁ h₂ h₃ r hl hu
  have hj₀ : 1 ≤ j := by omega
  have hj₁ : 1 ≤ j-1 := by omega
  have h₄ : n₀ ≤ n₀*j^4 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hj₀)
  have h₅ : Layout.height τ r ≤ width m^j :=
    Nat.floor_le_of_le (by rw [Nat.cast_pow]; exact (mul_le_of_le_one_left r.property.le hτ).trans hu)
  have h₆ : Layout.height τ (parent m r) ≤ width m^(j-1) := by
    have hw := (parent_height m τ r).1.trans h₅
    have he : width m^j = width m * width m^(j-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj₀]
      rw [pow_succ']
    rw [he] at hw
    exact Nat.le_of_mul_le_mul_left hw (width_pos m)
  have hc := h₁ r hl
  have hp := h₂ r hl
  unfold c at hc hp
  rw [add_mul,mul_assoc 16,mul_assoc (width m)] at hc hp
  have h₇ : 16*(width m*(32*(j-1)^4)) ≤ 16*(width m*(32*j^4)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.sub_le j 1) 4)))
  refine ⟨⟨hm,by omega,?_,h₅.trans (Nat.le_mul_of_pos_left _ hm.le)⟩,by omega,
    ⟨hm,by omega,?_,h₆.trans (Nat.le_mul_of_pos_left _ hm.le)⟩,by omega,⟨hm,?_⟩,hτ,hρ,hu⟩
  · rw [Survey.thickness,max_eq_right hj₀]
    omega
  · rw [Survey.thickness,max_eq_right hj₁]
    omega
  rw [Survey.thickness,max_eq_right hj₀,← mul_assoc]
  exact h₃ r hl

theorem Ready.location (h : Ready m j n₀ τ ρ r)
    (hp : ‖p‖ ≤ b) {x : Point 2} (hx : radius x ≤ 4) (i : Fin 2) :
    Exchange.Relay.Location m j d (Layout.mark 0 τ (Restore.Terminal.parent m r) x i) (Layout.mark p τ r x i) := by
  have hh := space hp h.short h.high hx
  have he : 4*d ≤ n := by
    have hv : 4*(inner ρ).val ≤ 1 := by
      linarith only [inner_le ρ,h.thin,(inner ρ).property]
    have hw : (d:ℝ) ≤ (inner ρ).val * n :=
      Nat.floor_le (mul_nonneg (inner ρ).property.le (Nat.cast_nonneg _))
    have hn := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast (by linarith only [hw,hn] : 4*(d:ℝ) ≤ n)
  obtain ⟨hl,hu⟩ := parent_height m τ r
  refine ⟨⟨h.room,(by omega : d ≤ n).trans h.child.upper,?_,h.child.large⟩,
    displacement hp _ _,⟨hl,hu,he⟩,h.child.upper,hh⟩
  exact (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans
    ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2*b)).trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
