module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Geometry
import Mathlib.Tactic.Linarith

/-! # Simultaneous placement of macroscopic and contact cutoffs

All comparisons take place after multiplication by the same physical
mesh. Integer division by four in the centering condition is handled
through a factor of eight and the lower bound on the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian Filter Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Cover
open Ward.Detector (point)
open Speed (spacing error)
open Peak.Wall (initial)
open Contact (width)

variable {ν : Mesh.Grid.Law} {i : Separate.Test} {ξ σ g ρ θ B : ℝ}

private theorem scaled_le {a : Spacing} {k n m : ℕ}
    (h : (k:ℝ) * (a.val*m) ≤ a.val*n) : k*m ≤ n := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_left _ a.property
  push_cast
  exact (mul_left_comm _ _ _).trans_le h

private theorem geometry_at {a : Spacing} {x : Fin i.n → Site} {d r m h l R : ℕ} {u : ℝ}
    (hi : FixedRadius ν i g) (hx : x ∈ Tail.points ν a i)
    (hg : 0 < g) (hg₁ : g ≤ 1)
    (hρ₀ : 2048*ρ ≤ g) (hρ₁ : B*ρ ≤ g/64) (hθ : 4*(64/g) ≤ θ)
    (s : Sizes a u g d) (hu : u ≤ 1/(8*θ)) (hr : 3*r ≤ d)
    (hm : 2 ≤ m ∧ ρ/4 ≤ a.val*m ∧ a.val*m ≤ ρ)
    (hh : 2 ≤ h ∧ (g/16)/4 ≤ a.val*h ∧ a.val*h ≤ g/16)
    (hl : 2 ≤ l ∧ (64/g)/4 ≤ a.val*l ∧ a.val*l ≤ 64/g)
    (hR : 2 ≤ R ∧ θ/4 ≤ a.val*R ∧ a.val*R ≤ θ) :
    Room a x d (wordRadius a g) (horizon a u) r m h l R B (1/g) := by
  have ha := a.property
  have ht : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hu₀ := s.positive
  have h₁ : 1/g ≤ a.val*l/16 := by
    linarith only [hl.2.1,show (64:ℝ)/g = 64*(1/g) by ring]
  have h₂ : 1 ≤ 1/g := (one_le_div hg).mpr hg₁
  have hf : 1 ≤ a.val*R := by
    linarith only [hθ,hR.2.1,h₂,show (64:ℝ)/g = 64*(1/g) by ring]
  have hd : 16*h ≤ l := scaled_le (by push_cast; linarith only [hh.2.2,h₁,h₂,hg₁])
  have hb := hi a x hx
  refine ⟨s.word (fun j => (hb.2 j).trans_lt ?_) hb.1,hr,hm.1,?_,?_,?_,
    by have := hh.1; omega,hd,?_,hf,?_,?_,?_,?_,?_⟩
  · rw [div_lt_div_iff₀ hg hu₀]
    linarith only [s.fixed,hg]
  · exact scaled_le (by push_cast; linarith only [s.word_bounds.1,hm.2.2,hρ₀])
  · apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_left _ ha
    push_cast
    linarith only [s.word_bounds.2,hg₁,hf]
  · have hh₁ : u^2 ≤ u := by nlinarith only [s.small,hu₀]
    have hp : 256*θ ≤ 32/u^2 := by
      rw [le_div_iff₀ (by positivity : 0 < u^2)]
      linarith only [(le_div_iff₀ (by positivity : 0 < 8*θ)).mp (hh₁.trans hu)]
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_left _ ha
    push_cast
    linarith only [s.horizon_bounds.1,hp,hR.2.2]
  · apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_left _ ha
    linarith only [hl.2.2,hR.2.1,hθ]
  · push_cast
    linarith only [hm.2.2,hρ₀,hg₁]
  · apply le_of_mul_le_mul_left _ ha
    rcases le_total B 0 with h|h
    · exact mul_nonpos_of_nonneg_of_nonpos ha.le
        (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)) |>.trans (mul_nonneg ha.le (Nat.cast_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left hm.2.2 h,hρ₁,hh.2.1]
  · intro j
    rw [mem_box_norm]
    apply le_of_mul_le_mul_left _ ha
    have hv : (l:ℝ) ≤ 8*((l/4:ℕ):ℝ) := by
      exact_mod_cast (show l ≤ 8*(l/4) by have := hh.1; omega)
    linarith only [mul_le_mul_of_nonneg_left hv ha.le,hb.2 j,h₁,h₂]
  · intro j k hj
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hb.1 j k hj,hh.2.2,hg]
  intro j
  rw [Interpolation.point_norm]
  exact hb.2 j

theorem geometry (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ)
    (hi : FixedRadius ν i g) (hg : 0 < g) (hg₁ : g ≤ 1) (hρ : 0 < ρ)
    (hρ₀ : 2048*ρ ≤ g) (hρ₁ : B*ρ ≤ g/64) (hθ : 4*(64/g) ≤ θ) :
    ∀ᶠ t in atTop, ∀ x ∈ Tail.points ν (spacing t) i,
      Room (spacing t) x (width ξ (2*σ) t) (wordRadius (spacing t) g)
        (horizon (spacing t) (error ξ t^σ)) (width ξ (3*σ) t) (initial ρ t)
        (initial (g/16) t) (initial (64/g) t) (initial θ t) B (1/g) := by
  have ht : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  filter_upwards [eventually_sizes hξ hξ₁ hσ hg hg₁,Ward.Blur.eventually_room hξ hξ₁ hσ,
    fraction_bounds hρ,fraction_bounds (by positivity : 0 < g/16),
    fraction_bounds (by positivity : 0 < 64/g),fraction_bounds ht,
    (Contact.tendsto_power hξ hσ).eventually_le_const (by positivity : 0 < 1/(8*θ))]
    with t s hr hm hh hl hR hu x hx
  exact geometry_at hi hx hg hg₁ hρ₀ hρ₁ hθ s hu hr.1 hm hh hl hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
