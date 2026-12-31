module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Center
public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Information
import ONModel3D.StatisticalMechanics.Cylinder.Shape.CenteredMode
import Mathlib.Tactic

/-! Starting at aspect ratio M, the three successive doublings and
both endpoint boxes fit in the interval of side lengths [L,2 M L]. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter High
open Stiffness.Slab (torusKernel)
open LeeYang (mean prior)
open scoped Topology

variable {N L a b d B : ℕ+} {β ρ m h h₀ δ : ℝ} {j : Fin N}

theorem prism_size (M : ℕ) [NeZero M] {w : ℕ+}
    (he : Even w.val) (hl : L.val ≤ w.val) (hu : w.val ≤ 2 * L.val) :
    Selected.Size (bound M).val L (side M w) w w := by
  have ha := Nat.le_mul_of_pos_left w.val (NeZero.pos M)
  have hb : M * w.val ≤ 2 * M * L.val := by
    rw [mul_comm 2 M, mul_assoc]
    exact Nat.mul_le_mul_left _ hu
  exact ⟨he.mul_left M, he, he, hl.trans ha, hl, hl, hb, ha.trans hb, ha.trans hb⟩

theorem compare_three (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (M : ℕ) [NeZero M]
    (hs : Separated N β (bound M) h₀) (hδ : 0 < δ) (hd : δ < 1) (P : ℕ) :
    ∀ᶠ L in Shape.widths, ∀ h : ℝ, (L.val:ℝ)^(-2+δ) ≤ h → h ≤ h₀ →
      Compared N L (side M L) L L (side M (2*L)) (2*L) (2*L) β h (3/(L.val:ℝ)^P) := by
  let j : Fin N := ⟨1,hN⟩
  have hj : j ≠ 0 := by intro h; have := congrArg Fin.val h; exact one_ne_zero this
  filter_upwards [compare_axis hβ hj hs hδ hd P, Shape.even] with L hc he h hh hh'
  have ha := prism_size (L := L) M he le_rfl (by omega)
  have hb := prism_size (L := L) (w := 2*L) M (even_two_mul L.val) (by
    change L.val ≤ 2 * L.val
    omega) le_rfl
  rw [side_twice] at hb ⊢
  have h₁ := hc _ _ _ ha h hh hh'
  have h₂ := hc L (2*side M L) L
    ⟨ha.eb,hb.ea,ha.ed,ha.lb,hb.la,ha.ld,ha.ub,hb.ua,ha.ud⟩ h hh hh'
  have h₃ := hc L (2*L) (2*side M L)
    ⟨ha.ed,hb.eb,hb.ea,ha.ld,hb.lb,hb.la,ha.ud,hb.ub,hb.ua⟩ h hh hh'
  have ht := (h₁.trans h₂.unrotate).trans h₃.unrotate.unrotate
  rwa [show 1/(L.val:ℝ)^P + 1/(L.val:ℝ)^P + 1/(L.val:ℝ)^P = 3/(L.val:ℝ)^P by ring] at ht

theorem magnetic_eq (N L : ℕ+) (β ρ m : ℝ) (M : ℕ) [NeZero M] (t : ℝ) :
    Shape.magnetic N L β ρ m M t = mag N (side M L) L L β (Shape.field L ρ m t) := by
  have he := Shape.axis_mean β ρ m t (0 : Fin N) (0 : Shape.Box L M)
  rw [ite_eq_left rfl] at he
  rw [← he, mag_mean, energy_tilt, ← FixedCenter.Large.Response.integral_fieldLaw_eq_mean]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
