module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Bulk
import ONModel3D.StatisticalMechanics.Cylinder.Tail.Lower
import ONModel3D.StatisticalMechanics.Cylinder.Tail.Upper
import Mathlib.Tactic

/-! Magnetization and second-moment comparison throughout the upper
factor-four interval, for every fixed integer aspect ratio. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open Filter
open High (Separated)
open Stiffness.Slab (fieldStiffness)

variable {N : ℕ+} {β ρ m δ : ℝ}

theorem close (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (M : ℕ) [NeZero M] (hs : ∃ h₀ > (0:ℝ), Separated N β (bound M) h₀)
    (hδ : 0 < δ) (hd : δ < 1) : Close N β ρ m M δ := by
  obtain ⟨h₀,hp,hs⟩ := hs
  have hδ' := half_pos hδ
  have hd' : δ/2 < 1 := by linarith only [hd]
  have hlim : ∀ᶠ L in Shape.widths, ∀ j : Fin N, j ≠ 0 →
      ∀ h : ℝ, (L.val:ℝ)^(-2+δ/2) ≤ h → h ≤ h₀ → h ≤ 1 →
      ∀ i, |moment L M j β h i - fieldStiffness β 0 j h| ≤ 1/(L.val:ℝ) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun hj =>
      bulk_moment hN hβ hj M hs hδ' hd'
  filter_upwards [compare_three hN hβ.le M hs hδ' hd' 2, hlim,
    Tail.lower_field hρ hm hδ, Tail.upper_small hρ hm zero_lt_one hd.le
      (lt_min hp zero_lt_one), Skew.width_limit.eventually_ge_atTop 3] with L hc hℓ hl hu hL t ht
  have hh := hl t ht
  have hh' := le_min_iff.mp (hu t (by simpa only [one_mul] using ht.2))
  refine ⟨?_, fun j hj => hℓ j hj _ hh hh'.1 hh'.2⟩
  rw [magnetic_eq, magnetic_eq, Excess.field_double]
  refine (hc _ hh hh'.1).one.trans ?_
  have hp := Shape.width_pos L
  field_simp
  exact hL

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
