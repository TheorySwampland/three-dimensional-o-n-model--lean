module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Price

/-! Uniform pressure estimate for the actual open rectangular column.
Both open lengths are even, in either order. The circumference is
arbitrary. The coefficient of the edge length is fixed first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Scaling.Equator.Loop.Time.Light.Slab
open Balance (reflected)
open Balance.Heat.Board.Time (interval)
open Balance.Joint.Column.Layer (Face layer)
open Balance.Joint.Column (panel)
open Balance.Joint (mass)
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

open Filter StatisticalMechanics

private theorem halve {s : ℕ+} (hs : Even s.val) : ∃ m : ℕ+, s = m + m := by
  obtain ⟨x,hx⟩ := hs
  have h : 0 < x := by have := s.pos; omega
  exact ⟨⟨x,h⟩,Subtype.ext hx⟩

theorem rectangle :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ m t b : ℕ+,
        Even m.val → Even t.val →
        2*R.val ≤ m.val → m.val ≤ C*R.val →
        2*R.val ≤ t.val → t.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val →
      ∀ᶠ n in atTop, mass (panel (interval (layer n m b) t.val)) ≤
        Real.exp ((m.val:ℝ)*t.val*b.val*Flat.pressure + K*b.val+ε*R.val) := by
  obtain ⟨K,hK,h⟩ := price
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [h hC hε] with R hR m t b hm ht hm₀ hm₁ ht₀ ht₁ hb₀ hb₁
  rcases le_total t.val m.val with hl | hl
  · obtain ⟨s,rfl⟩ := halve ht
    let k := m.val - (s+s).val
    change 2*R.val ≤ s.val+s.val at ht₀
    change s.val+s.val ≤ m.val at hl
    have hsm : m.val = 2*s.val+k := by
      change m.val = 2*s.val+(m.val-(s.val+s.val))
      omega
    have hs₀ : R ≤ s := by change R.val ≤ s.val; omega
    have hs₁ := (Nat.cast_le.mpr (show s.val ≤ m.val by omega)).trans hm₁
    have hk := (Nat.cast_le.mpr (show k ≤ m.val by omega)).trans hm₁
    filter_upwards [hR s b k hs₀ hs₁ hb₀ hb₁ hk] with n hn
    refine (panel_width n s m b k hsm).trans (hn.trans_eq ?_)
    rw [← hsm,show 2*s.val = (s+s).val from two_mul _,mul_comm ((s+s).val:ℝ)]
  obtain ⟨s,rfl⟩ := halve hm
  let k := t.val - (s+s).val
  change 2*R.val ≤ s.val+s.val at hm₀
  change s.val+s.val ≤ t.val at hl
  have hst : t.val = 2*s.val+k := by
    change t.val = 2*s.val+(t.val-(s.val+s.val))
    omega
  have hs₀ : R ≤ s := by change R.val ≤ s.val; omega
  have hs₁ := (Nat.cast_le.mpr (show s.val ≤ t.val by omega)).trans ht₁
  have hk := (Nat.cast_le.mpr (show k ≤ t.val by omega)).trans ht₁
  filter_upwards [hR s b k hs₀ hs₁ hb₀ hb₁ hk] with n hn
  refine (panel_height n s t b k hst).trans (hn.trans_eq ?_)
  rw [← hst,show 2*s.val = (s+s).val from two_mul _]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
