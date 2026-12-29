module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Trace
public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Pressure
import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Ring
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the cubical pressure error to all comparable rectangular periods -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat

open StatisticalMechanics PhaseDiagram
open Cylinder.High (Torus)
open Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator


open Cylinder

variable {β P : ℝ}

theorem full_cube (hβ : 0 ≤ β) (L : ℕ+) (hL : Even L.val) :
    full β L L L = Spectral.partition 2 L β L.val := by
  have h₁ : 0 < L.val := L.pos
  have h₂ : 2 ≤ L.val := by obtain ⟨k,hk⟩ := hL; omega
  rw [Periodic.partition 2 L hβ h₂]
  rfl

private theorem width_above (L b d : ℕ+) {f : ℕ+ → Prop}
    (h : ∀ᶠ R in Shape.widths, f R) :
    ∃ R : ℕ+, Even R.val ∧ L ≤ R ∧ b ≤ R ∧ d ≤ R ∧ f R := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Shape.eventually_width.mp h)
  have h₁ : 0 < R.val := R.pos
  let t := R.val + L.val + b.val + d.val
  let J : ℕ+ := ⟨t+t,by unfold t; omega⟩
  have he : Even J.val := ⟨t,rfl⟩
  refine ⟨J,he,?_,?_,?_,hR J ?_ he⟩
  · change L.val ≤ t + t; unfold t; omega
  · change b.val ≤ t + t; unfold t; omega
  · change d.val ≤ t + t; unfold t; omega
  · change R.val ≤ t + t; unfold t; omega

theorem law_le_density (hβ : 0 ≤ β) (h : Skew.Input 2 β P) (L b d : ℕ+) :
    P ≤ density β L b d := by
  obtain ⟨R,he,hL,hb,hd,hR⟩ := width_above L b d h.1
  refine le_trans ?_ (density_mono hβ hL hb hd)
  have hr := R.pos
  rw [density,full_cube hβ R he,le_div_iff₀ (by positivity)]
  exact (le_of_eq (show P * (R.val * (R.val:ℝ) * R.val) = (R.val:ℝ)^3 * P by ring)).trans hR

theorem log_lower (hβ : 0 ≤ β) (h : Skew.Input 2 β P) (L b d : ℕ+) :
    (L.val:ℝ)*b.val*d.val*P ≤ Real.log (full β L b d) := by
  have hl := L.pos
  have hb := b.pos
  have hd := d.pos
  have he := law_le_density hβ h L b d
  rw [density, le_div_iff₀ (by positivity), mul_comm P] at he
  exact he

theorem density_upper (hβ : 0 ≤ β) (h : Skew.Input 2 β P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in Shape.widths, ∀ L b d : ℕ+, R ≤ L → R ≤ b → R ≤ d →
      density β L b d ≤ P + ε / (R.val:ℝ)^2 := by
  filter_upwards [Shape.even,h.2.eventually (ge_mem_nhds hε)] with R he hr L b d hL hb hd
  have hp : (0:ℝ) < R.val := by exact_mod_cast R.pos
  have hh := (div_le_iff₀ hp).mp hr
  refine (density_mono hβ hL hb hd).trans ?_
  rw [density,full_cube hβ R he,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (R.val:ℝ)^3 * P + ε * R.val := by linarith only [hh]
    _ = _ := by field_simp

theorem log_upper (hβ : 0 ≤ β) (h : Skew.Input 2 β P) {ε C : ℝ}
    (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ R in Shape.widths, ∀ L b d : ℕ+, R ≤ L → R ≤ b → R ≤ d →
      L.val ≤ C*R.val → b.val ≤ C*R.val → d.val ≤ C*R.val →
      Real.log (full β L b d) ≤ (L.val:ℝ)*b.val*d.val*P + ε*R.val := by
  filter_upwards [density_upper hβ h (show 0 < ε/C^3 by positivity)] with
    R hr L b d hL hb hd h₁ h₂ h₃
  have hR : (0:ℝ) < R.val := by exact_mod_cast R.pos
  have hl := L.pos
  have hb' := b.pos
  have hd' := d.pos
  have ht := hr L b d hL hb hd
  rw [density, div_le_iff₀ (by positivity), add_mul, mul_comm P] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  have hv : (L.val:ℝ)*b.val*d.val ≤ C*R.val * (C*R.val) * (C*R.val) := by gcongr
  exact (mul_le_mul_of_nonneg_left hv (by positivity :
    0 ≤ ε/C^3/(R.val:ℝ)^2)).trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat
end
