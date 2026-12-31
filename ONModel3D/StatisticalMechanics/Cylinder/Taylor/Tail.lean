module

public import ONModel3D.StatisticalMechanics.Cylinder.Taylor.Moment
public import ONModel3D.StatisticalMechanics.Cylinder.High.Scale
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
import ONModel3D.StatisticalMechanics.Cylinder.Skew.Window
import Mathlib.Tactic

/-! On the top quarter-to-full field interval, all transverse kernels
obey the twelfth-power tail bound at the common inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor

open Filter
open Shape (widths width_pos)
open Excess (upper)
open scoped Topology

variable {N B L : ℕ+} {M : ℕ} [NeZero M] {β ρ m d t h₀ : ℝ}

def Sparse (L : ℕ+) (M : ℕ) [NeZero M] (j : Fin N) (β h d : ℝ) : Prop :=
  ∀ x : Shape.Box L M, (L.val:ℝ)^(1-d/4) ≤ radius x →
    (L.val:ℝ)^12 * kernel L M j β h x ≤ 1

private theorem field_upper (L : ℕ+) (ρ m d : ℝ) :
    Shape.field L ρ m (upper d L) = ρ / m * (L.val:ℝ)^(-2+d) := by
  have hl := width_pos L
  rw [Shape.field, upper, Real.rpow_add hl, Real.rpow_neg hl.le, Real.rpow_two]
  ring

private theorem field_bounds (hρ : 0 < ρ) (hm : 0 < m)
    (ht : t ∈ Set.Icc (upper d L / 4) (upper d L)) :
    ρ / m / 4 * (L.val:ℝ)^(-2+d) ≤ Shape.field L ρ m t ∧
      Shape.field L ρ m t ≤ ρ / m * (L.val:ℝ)^(-2+d) := by
  have he := field_upper L ρ m d
  rw [show ρ / m / 4 * (L.val:ℝ)^(-2+d) = Shape.field L ρ m (upper d L) / 4 by rw [he]; ring,
    ← he]
  unfold Shape.field
  constructor
  · rw [div_right_comm, mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 hρ.le) (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hρ.le) (by positivity)

private theorem field_small (ρ m : ℝ) (hd : d < 1/1000) :
    Tendsto (fun L : ℕ+ => ρ / m * (L.val:ℝ)^(-2+d)) widths (𝓝 0) := by
  have hg := ((tendsto_rpow_atTop (by linarith : 0 < 2-d)).comp
    Skew.width_limit).inv_tendsto_atTop
  have hc := hg.const_mul (ρ/m)
  rw [mul_zero] at hc
  refine hc.congr fun L => ?_
  change ρ / m * ((L.val:ℝ)^(2-d))⁻¹ = _
  rw [show -2+d = -(2-d) by ring, Real.rpow_neg (width_pos L).le]

theorem sparse (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < d) (hd : d < 1/1000)
    (hh₀ : 0 < h₀) (hB : M ≤ B.val) (htail : High.Mesoscopic N β B h₀) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (upper d L / 4) (upper d L), ∀ j : Fin N, j ≠ 0 →
      0 < Shape.field L ρ m t ∧ Shape.field L ρ m t ≤ h₀ ∧ Sparse L M j β (Shape.field L ρ m t) d := by
  have hj (j : Fin N) : ∀ᶠ L in widths, ∀ t ∈ Set.Icc (upper d L / 4) (upper d L),
      j ≠ 0 → 0 < Shape.field L ρ m t ∧ Shape.field L ρ m t ≤ h₀ ∧
        Sparse L M j β (Shape.field L ρ m t) d := by
    by_cases h : j = 0
    · exact .of_forall fun _ _ _ hn => (hn h).elim
    have hc : 0 < ρ / m / 4 := by positivity
    filter_upwards [Shape.even, (field_small ρ m hd).eventually_le_const hh₀,
      htail.scaled hδ (by linarith) hc zero_lt_one h 12] with L hL hs ht t hw _
    have h₁ := Nat.le_mul_of_pos_left L.val (NeZero.pos M)
    have h₂ := Nat.mul_le_mul_right L.val hB
    have hsize : Selected.Size B.val L (period M L) L L :=
      ⟨hL.mul_left M,hL,hL,h₁,le_rfl,le_rfl,h₂,h₁.trans h₂,h₁.trans h₂⟩
    obtain ⟨hu,hv⟩ := field_bounds hρ hm hw
    refine ⟨lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (width_pos L) _)) hu,
      hv.trans hs, fun x hx => ?_⟩
    exact ht _ _ _ hsize _ hu (hv.trans hs) x (by rw [one_mul]; exact hx)
  filter_upwards [eventually_all.mpr hj] with L hL t ht j h
  exact hL j t ht h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor
end
