module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Zero.Move
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Scale

/-! The visible region and its ordinary strip. On the last order the first layer may
start at the mirror. A translation by one site places this layer in the positive slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Filter

variable {A s w : ℝ} {p : ℤ} {R r : ℕ} {x : Site}

/-- The ordinary part of the actual sites. -/
def core (S : Finset Site) (A : ℝ) (R r : ℕ) (p : ℤ) : Finset Site :=
  (ahead S A R r p).filter fun x => (x 0:ℝ) ≤ p + 2*length A R r

/-- The exceptional part of the actual sites. -/
def outer (S : Finset Site) (A : ℝ) (R r : ℕ) (p : ℤ) : Finset Site :=
  ahead S A R r p \ core S A R r p

/-- The deterministic geometric conditions at an admissible terminal order. -/
structure Region (s w A : ℝ) (R r : ℕ) (p : ℤ) : Prop where
  height : 10 ≤ A
  radius : 16 ≤ R
  large : 216 ≤ r
  last : r ≤ lastOrder A R
  scale : (r:ℝ)^A ≤ R
  width : w ≤ 1/8
  plane : Possible (slab s w R) A R r p

theorem region (hA : 10 ≤ A) :
    ∀ᶠ r : ℕ in atTop, ∀ R ≥ 16, r ≤ lastOrder A R → ∀ s w : ℝ, w ≤ 1/8 →
      ∀ p, Possible (slab s w R) A R r p → Region s w A R r p := by
  filter_upwards [eventually_ge_atTop 216, Deficit.Subspace.radius_ge
    (show 0 ≤ A by linarith)] with r hr h R hR hl _ _ hw _ hp
  exact ⟨hA,hR,hr,hl,h R (by omega) hl,hw,hp⟩

namespace Region

variable (h : Region s w A R r p)
include h

theorem order : 1 ≤ r := (by norm_num : 1 ≤ 216).trans h.large

theorem order' : (1:ℝ) ≤ r := by exact_mod_cast h.order

theorem length_lower : (r:ℝ)^2 ≤ length A R r :=
  Deficit.Subspace.length_large h.order h.scale

theorem length_one : 1 ≤ length A R r := (one_le_pow₀ h.order').trans h.length_lower

theorem length_upper : 32*length A R r ≤ R :=
  Deficit.Subspace.length_small ((by norm_num : 128 ≤ 216).trans h.large) h.height _

theorem thick : (r:ℝ)^(3-A)*R = r * length A R r := by
  rw [length,show 3-A = 2-A+1 by ring,Real.rpow_add_one (Nat.cast_pos.mpr h.order).ne']
  ring

theorem range : 1/(R:ℝ) ≤ (r:ℝ)^(3-A) ∧ (r:ℝ)^(3-A) ≤ 1 := by
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr ((by norm_num : 1 ≤ 16).trans h.radius)
  rw [div_le_iff₀ hR,h.thick]
  exact ⟨one_le_mul_of_one_le_of_one_le h.order' h.length_one,
    Real.rpow_le_one_of_one_le_of_nonpos h.order' (by linarith [h.height])⟩

theorem gap_small : gap A R r ≤ length A R r := by
  rw [gap]
  split
  · rw [Deficit.Subspace.length_formula h.order]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.order')
  · exact zero_le_one.trans h.length_one

theorem front (hx : x ∈ ahead (slab s w R) A R r p) :
    p ≤ x 0 ∧ x 0 ≤ p + R/2 ∧ |x 1| ≤ R ∧ |x 2| ≤ R := by
  obtain ⟨hx,h₀,-⟩ := mem_filter.mp hx
  exact ⟨by exact_mod_cast (show (p:ℝ) ≤ x 0 by linarith [gap_nonneg A R r]),
    slab_front (by linarith [h.height]) h.order h.width h.radius h.plane ⟨x,hx⟩⟩

theorem shift (hx : x ∈ ahead (slab s w R) A R r p) {d : ℕ} (hd : d < ⌈length A R r⌉₊) :
    slide (1-p+d) x ∈ slab 1 1 R := by
  obtain ⟨hx₁,hx₂,ht⟩ := h.front hx
  refine slide_mem le_rfl ht (by omega) ?_
  have hk : 2*x 0 ≤ 2*p+(R:ℤ) := by omega
  have hk' : 2*(x 0:ℝ) ≤ 2*p+(R:ℝ) := by exact_mod_cast hk
  push_cast
  linarith [Nat.lt_ceil.mp hd,h.length_upper,h.length_one]

theorem shift_core (hx : x ∈ core (slab s w R) A R r p)
    {d : ℕ} (hd : d < ⌈length A R r⌉₊) :
    slide (1-p+d) x ∈ slab 1 ((r:ℝ)^(3-A)) R := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hx₁,_,ht⟩ := h.front hx
  refine slide_mem h.range.2 ht (by omega) ?_
  rw [h.thick]
  push_cast
  have hr : (216:ℝ) ≤ r := by exact_mod_cast h.large
  nlinarith [Nat.lt_ceil.mp hd,h.length_one]

theorem shift_first (hx : x ∈ core (slab s w R) A R r p) :
    slide (1-p) x ∈ slab 1 ((r:ℝ)^(3-A)) R := by
  simpa using h.shift_core hx (d := 0) (Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; linarith [h.length_one]))

theorem shift_count : (R:ℝ)/⌈length A R r⌉₊ ≤ (r:ℝ)^(A-2) := by
  have hl := zero_lt_one.trans_le h.length_one
  have h₁ := Nat.le_ceil (length A R r)
  rw [div_le_iff₀ (hl.trans_le h₁)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [length,mul_left_comm,← Real.rpow_add (Nat.cast_pos.mpr h.order),
    show A-2+(2-A) = 0 by ring,Real.rpow_zero,mul_one]

end Region

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
