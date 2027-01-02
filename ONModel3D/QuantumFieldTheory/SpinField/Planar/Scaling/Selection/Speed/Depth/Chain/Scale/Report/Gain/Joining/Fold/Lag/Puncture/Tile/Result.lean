module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After fixing the aperture, the mesh pays every requested power of the window scale. A single exceptional volume covers the main region and the references of every occurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open Critical Network MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready)
open Contact (Words)
open Survey (Index)
open Real (exp)
open scoped Topology Classical symmDiff

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {j : ℕ} {a v R r δ ε σ : ℝ} {x y z : Point 2} {i c : Site}

open Meet (PositiveScale depth window)
open Real (log)

theorem cost {β : ℝ} (hβ : 1 < β) (σ : ℝ) (E : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ W : ℝ, ((E:ℝ)+2*σ)*W ≤ log β/2*j →
      (2+3*(j:ℝ))*((8*(3*β*exp (σ*W))^2*Letter.Period.Magnetic.Recovery.Local.Grid.unit)*(3*(β^j)⁻¹)) ≤ exp (-(E:ℝ)*W) := by
  let C := 5*(8*(3*β)^2*Letter.Period.Magnetic.Recovery.Local.Grid.unit)*3
  have hu : 0 ≤ Letter.Period.Magnetic.Recovery.Local.Grid.unit := measureReal_nonneg
  have hp := zero_lt_one.trans hβ
  filter_upwards [Relay.Clock.polynomial (half_pos (Real.log_pos hβ)) C 1,eventually_ge_atTop 1]
    with j hj hj' W hw
  rw [pow_one] at hj
  have h₀ : 2+3*(j:ℝ) ≤ 5*j := by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hj']
  refine (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans ?_
  have h₁ : (β^j)⁻¹ = exp (-((j:ℝ)*log β)) := by
    rw [Real.exp_neg,Real.exp_natCast_mul,Real.exp_log hp]
  rw [h₁,show 5*(j:ℝ)*((8*(3*β*exp (σ*W))^2*Letter.Period.Magnetic.Recovery.Local.Grid.unit)*(3*exp (-((j:ℝ)*log β)))) =
    C*j*(exp (σ*W)*exp (σ*W)*exp (-((j:ℝ)*log β))) by unfold C; ring]
  refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hw]

variable {l : Filter ℕ} {w : ℕ → ℝ}

theorem result (F : Flow.Frame κ) (hw : PositiveScale l w) (hτ : b.unit.val ≤ 1)
    (hσ : 0 ≤ σ) (E : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, let j := depth w D s
      ∀ t : F.Tone, ∀ u : Words t, ∀ ε : ℝ, Ready ε t j u →
        MeasureTheory.volume (lost b j u (exp (-σ*window w s)) (exp (σ*window w s))) ≤
          ENNReal.ofReal (w s^E) := by
  have hp := half_pos (Real.log_pos F.period_gt)
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (((E:ℝ)+2*σ)/(log F.period/2))] with D hD hd
  filter_upwards [hw.large,hw.pos,(Whitney.Read.depth_top hw hD).eventually
    (cost F.period_gt σ E)] with s hs hs' hc
  intro j t u ε hu
  have hW := zero_le_one.trans hs
  have h₁ : ((E:ℝ)+2*σ)*window w s ≤ log F.period/2*j := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hd) hW,
      mul_le_mul_of_nonneg_left (Meet.lower_depth w D s) hp.le]
  refine (volume_le hu hτ ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) hW)⟩
    (Real.one_le_exp_iff.mpr (mul_nonneg hσ hW))).trans
    (ENNReal.ofReal_le_ofReal ((hc _ h₁).trans ?_))
  have he : w s^E = exp ((E:ℝ)*log (w s)) := by rw [Real.exp_natCast_mul,Real.exp_log hs']
  rw [he,Real.exp_le_exp,window]
  linarith only [Nat.cast_nonneg (α := ℝ) E]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
