module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Root

/-! The cost of moving two ordinary labels to the same site depends on
the inner radius. The volume threshold works for all smaller radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Thermal.Exclusion.Wall.Response.Vector (outside)
open Thermal.Length.Arrival (four four_nonneg place place_eq)
open Equator.Window.Ramp.Budget.Trial.Wired.Spread (factor factor_pos of_fixed unpinned)

theorem point (ht : Current.BoundedTwist) :
    ∃ T > (0 : ℝ), ∀ β : Length.Band, ∀ d : ℕ, (d:ℝ)*m β ≤ 1 → ∀ᶠ N : ℕ in atTop,
      ∀ s : ℕ, 1 ≤ s → 100*s ≤ d → ∀ x y : ↥(box N), x.val ∈ box s → y.val ∈ box s →
        let A := graph β d N
        amplitude (XY.freeState β) s * four A none none (some x) (some y) 1 ≤
          T * axial (XY.freeState β) s *
          (four A none none (some x) (some x) 1 + four A none none (some y) (some y) 1) := by
  obtain ⟨α,C,_,_,hc,hrow⟩ := Power.rows_of_current ht
  obtain ⟨e,he,K₀,hK,L,hu⟩ := free ht
  obtain ⟨K₁,hp⟩ := prices ht he
  let K := max K₀ K₁
  have hf := factor_pos (hK.trans (le_max_left K₀ K₁))
  refine ⟨factor K * (e*C),mul_pos hf (mul_pos he (zero_lt_one.trans_le hc)),fun β d hm => ?_⟩
  filter_upwards [eventually_ge_atTop (d+1),eventually_ge_atTop (L*d)] with N hN hL
  intro s hs hd x y hx hy A
  have hsd : s ≤ d := by omega
  have hsm := (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hsd)
    (Thermal.m_nonneg (Length.in_band β.property))).trans hm
  have hloc := hu K (le_max_left ..) β s hs hsm N ((Nat.mul_le_mul_left L hsd).trans hL)
  have hroom : ∀ u ∈ box s, 0+u ∈ box N := by
    intro u h₀
    rw [zero_add]
    exact Critical.Cut.box_subset (by omega : s ≤ N) h₀
  have heq (u) (h₀ : u ∈ box s) : (place N 0 u).val = u :=
    (place_eq hroom u h₀).trans (zero_add u)
  have hm' (u) (h₀ : u ∈ box s) : (place N 0 u).val ∈ box s := by
    rw [heq u h₀]
    exact h₀
  have hr := hp K (le_max_right ..) β s d N hs hd hm hN
  have hl := of_fixed (S := outside (d+1) N) hloc
    (fun i hi => unpinned (Critical.Cut.box_subset hsd (hm' i hi)))
    (fun i hi => (hr _ _ (hm' i hi) (hm' i hi)).1)
    (fun i hi j hj => (hr _ _ (hm' i hi) (hm' j hj)).2.1)
    (fun i hi j hj => (hr _ _ (hm' i hi) (hm' j hj)).2.2)
  have hw := hl.pointwise hloc hx hy
  rw [show place N 0 x.val = x from Subtype.ext (heq _ hx),
    show place N 0 y.val = y from Subtype.ext (heq _ hy)] at hw
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (four_nonneg ..) (four_nonneg ..)))
  have hg := level_small (hrow β β.property d hm) hs hsd
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg he.le) hf.le).trans_eq
    (by rw [mul_assoc, mul_assoc])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread
