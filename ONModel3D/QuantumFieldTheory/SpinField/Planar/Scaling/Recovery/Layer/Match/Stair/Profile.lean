module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The sharp cell average and the smooth sine probe satisfy the
same magnetic profile bounds at all microscopic scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open Critical
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Letter.Bump (unit unit_nonneg)

variable {ν : State} {l : ℕ} {α C b W : ℝ} {f : RealTest} {w : Site → ℝ}

private theorem normalized (g : Growth ν α C) (hl : 1 ≤ l)
    (hb : 0 < b) (hw : 0 ≤ W) (hn : ∀ x ∈ box l, 0 ≤ w x)
    (hm : b * (box l).card ≤ ∑ x ∈ box l, w x)
    (hu : ∀ x ∈ box l, |w x| ≤ W) :
    Profile ν l (b/C) (3*C^2*W) (fun x => unit ν l 1 * w x) := by
  have hc := g.constant_pos
  have hd := unit_nonneg ν l zero_le_one
  have he := leg_pos g.free l
  have hp : 0 < (width l:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have ht : ((box l).card:ℝ) = (width l:ℝ)^3 := by rw [box_card,Nat.cast_pow]; rfl
  obtain ⟨h₁,h₂⟩ := axial_unit g hl
  refine ⟨div_pos hb hc,by positivity,fun i hi => mul_nonneg hd (hn i hi),?_,?_⟩
  · rw [← Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hd)
    rw [div_le_iff₀ he,unit_eq,ht]
    calc
      _ = b * (1/C) := by ring
      _ ≤ b * (Letter.Bump.scale ν l * leg ν l) := mul_le_mul_of_nonneg_left h₁ hb.le
      _ = _ := by field_simp
  intro x hx
  rw [abs_mul,abs_of_nonneg hd]
  refine (mul_le_mul_of_nonneg_left (hu x hx) hd).trans ?_
  rw [ht,le_div_iff₀ (by positivity),unit_eq]
  exact (show _ = Letter.Bump.scale ν l * leg ν l * W by field_simp).trans_le
    (mul_le_mul_of_nonneg_right h₂ hw)

theorem profiles (g : Growth ν α C) (hp : 0 < f 0) (hn : ∀ p, 0 ≤ f p) :
    ∃ a V : ℝ, 0 < a ∧ ∀ l : ℕ, 1 ≤ l →
      Profile ν l a V (flat ν l) ∧ Profile ν l a V (window ν l f) := by
  obtain ⟨b,hb,hb',hm⟩ := mass hp hn
  obtain ⟨W,hW,hu⟩ := bound (fun _ : Unit => f)
  have hw := zero_le_one.trans hW
  refine ⟨b/C,3*C^2*W,div_pos hb g.constant_pos,?_⟩
  intro l hl
  constructor
  · have hh : b * (box l).card ≤ ∑ _ ∈ box l, (1:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hb'
    unfold flat
    simpa only [mul_one] using
      normalized g hl hb hw (w := fun _ => 1) (fun _ _ => zero_le_one) hh
        (fun _ _ => (abs_one.trans_le hW))
  exact normalized g hl hb hw (w := fun x => f (point l x))
    (fun _ _ => hn _) (hm l hl) (hu () l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
