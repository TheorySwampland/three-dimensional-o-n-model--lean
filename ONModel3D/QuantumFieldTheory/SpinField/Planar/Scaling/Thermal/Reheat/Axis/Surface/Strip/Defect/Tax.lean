module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Tax

/-! Specialize the thermal four-hole pressure allowance to every fitted defect layout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Filter StatisticalMechanics UniqueCFT.Entropy
open Equator.Loop.Time.Lower.Average.Defect (Layout)
open Equator.Loop.Time.Lower.Average.Defect.Tax (geometry side top time eventually_width close)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active)
open Planar.Recovery.Plane.Balance.Optimize (price)
open scoped Classical

theorem tax :
    ∃ K₀ : ℕ → ℝ, (∀ q, 0 ≤ K₀ q) ∧
      ∀ (C : ℕ), 0 < C → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
        ∀ (β : Length.Band) {g : Layout} {J s₀ m : ℕ} {r : ℝ} {B E : Finset Sweep.Site} {K : ℕ → ℝ},
          K₀ g.q₁ ≤ K g.q₁ → g.Fits J K s₀ C M r m B E →
            ∀ᶠ n in atTop,
              ∃ h : Matrix (Active g.d g.b n) (Active g.d g.b n) ℝ, h.PosDef ∧
                ∀ a' c' : ℕ+,
                  let Z := Stretch.Single.value β g.d a' g.b₀ c' g.b g.gap n h
                  let Z₄ := price (Stretch.outer β g.d (side g) g.u (top g) g.b g.gap n) h⁻¹
                  (Z^4*Z₄)*Real.exp (8*(g.d.val:ℝ)*((g.h:ℝ)+1)*(4*(g.L:ℝ))*Strip.Flat.pressure β) ≤
                    Real.exp (8*(g.s.val:ℝ)^2*(4*(g.L:ℝ))*Strip.Flat.pressure β +
                      K g.q₁*g.b₀.val+K g.q₁*g.gap+ε*g.R.val) := by
  obtain ⟨K₀,hK₀,hrow⟩ := Joint.Row.estimate
  refine ⟨K₀,hK₀,fun C hC ε hε => ?_⟩
  obtain ⟨M,hM⟩ := eventually_width (hrow (C := (C:ℝ)) (by exact_mod_cast hC) hε)
  refine ⟨M,fun β {g} {_ _ _ _ _ _ K} hK fit => ?_⟩
  have geo := geometry fit
  have hR := hM g.R fit.width_even fit.width_large
  have scale (a : ℕ+) (ha : a.val ≤ C*g.R.val) : (a.val:ℝ) ≤ (C:ℝ)*g.R.val := by
    exact_mod_cast ha
  have hw := hR β g.d (side g) g.b₀ g.u (top g) (time g) g.q₁ g.b g.gap
    geo.d_min (scale _ geo.d_max) geo.side_min (scale _ geo.side_max)
    geo.short_min (scale _ geo.short_max) geo.u_min (scale _ geo.u_max)
    geo.top_min (scale _ geo.top_max) geo.time_min (scale _ geo.time_max)
    geo.d_alignment geo.side_alignment geo.short_alignment geo.short_u geo.short_top
    geo.repeats geo.active geo.gap_odd geo.period geo.seam_room geo.active_min geo.gap_min
  filter_upwards [hw] with n ⟨h,hh,hclose⟩
  refine ⟨h,hh,fun a' c' => close fit hK ?_⟩
  have hz := hclose a' c'
  have ha : (2*g.d+2*side g : ℕ+).val = 2*g.d.val+2*(side g).val := rfl
  have hb : (2*g.u+2*top g : ℕ+).val = 2*g.u.val+2*(top g).val := rfl
  dsimp only at hz
  rw [ha,hb] at hz
  push_cast [Nat.cast_sub geo.short_u] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
