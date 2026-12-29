module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Orbit
public import UniqueCFT.Entropy.Isolated.Extension
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized disk probe expands and the exclusion disk contracts
as the radius ratio increases. Both changes increase the exterior reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Real Metric MeasureTheory UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Kosaki
open scoped Pointwise

def core (κ : ℝ) := ball (0:ℂ) (1-thickness κ)

def hull (κ : ℝ) := ball (0:ℂ) (1+thickness κ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {κ s r : ℝ}

def ring (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (κ : ℝ) :=
  mutualInfo Ω (M (core κ)) (M (hull κ)).commutant

private theorem denom_pos (hκ : κ ∈ Ioo (1:ℝ) 2) : 0 < κ+1 :=
  add_pos (zero_lt_one.trans hκ.1) zero_lt_one

private theorem thickness_lt (hs : s ∈ Ioo (1:ℝ) 2) (hκ : κ ∈ Ioo (1:ℝ) 2) (hsk : s < κ) :
    thickness κ < thickness s :=
  (div_lt_div_iff₀ (denom_pos hκ) (denom_pos hs)).mpr (by linarith only [hsk])

theorem core_pos (hκ : κ ∈ Ioo (1:ℝ) 2) : 0 < 1-thickness κ :=
  sub_pos.mpr ((div_lt_one (denom_pos hκ)).mpr (by linarith only [hκ.1]))

theorem hull_pos (hκ : κ ∈ Ioo (1:ℝ) 2) : 0 < 1+thickness κ :=
  add_pos zero_lt_one (one_div_pos.mpr (denom_pos hκ))

theorem core_inside (hκ : κ ∈ Ioo (1:ℝ) 2) : closure (core κ) ⊆ hull κ := by
  have ht : 0 < thickness κ := one_div_pos.mpr (denom_pos hκ)
  exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith only [ht]))

theorem core_strict (hs : s ∈ Ioo (1:ℝ) 2) (hκ : κ ∈ Ioo (1:ℝ) 2) (hsk : s < κ) :
    closure (core s) ⊆ core κ :=
  closure_ball_subset_closedBall.trans (closedBall_subset_ball (sub_lt_sub_left (thickness_lt hs hκ hsk) 1))

theorem hull_strict (hs : s ∈ Ioo (1:ℝ) 2) (hκ : κ ∈ Ioo (1:ℝ) 2) (hsk : s < κ) :
    closure (hull κ) ⊆ hull s :=
  closure_ball_subset_closedBall.trans (closedBall_subset_ball (add_lt_add_right (thickness_lt hs hκ hsk) 1))

theorem ring_mono (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hf : Isolated.ExteriorFinite Ω M) :
    MonotoneOn (ring Ω M) (Ioo (1:ℝ) 2) := by
  intro s hs κ hκ hsk
  have ht : thickness κ ≤ thickness s :=
    one_div_le_one_div_of_le (denom_pos hs) (add_le_add_left hsk 1)
  have hl := hm.isotone (show core s ⊆ core κ from ball_subset_ball (sub_le_sub_left ht 1))
  have hr := anti (hm.isotone (show hull κ ⊆ hull s from ball_subset_ball (add_le_add le_rfl ht)))
  have hf' := hf (core κ) (hull κ) isOpen_ball isBounded_ball isOpen_ball
    ⟨0,mem_ball_self (hull_pos hκ)⟩ (core_inside hκ)
  exact setIntegral_mono_on (hf'.mono hΩ hl hr) hf' measurableSet_Ioi
    (fun _ ht' => sub_le_sub (resolvent_mono hΩ hl hr ht') le_rfl)

theorem ring_scale (S : Finset Sweep.Site → ℝ) (hκ : κ ∈ Ioo (1:ℝ) 2) (hr : 0 < r) :
    exteriorCost S (ball 0 (κ*r)) (ball 0 (κ*r+2*r)) =
      exteriorCost S (magnify ((κ+1)*r) (core κ)) (magnify ((κ+1)*r) (hull κ)) := by
  let L := (κ+1)*r
  have hL : 0 < L := mul_pos (denom_pos hκ) hr
  have hunit : (κ+1)*thickness κ = 1 := by rw [thickness, mul_one_div, div_self (denom_pos hκ).ne']
  have hmul : L*thickness κ = r := calc
    L*thickness κ = (κ+1)*thickness κ*r := by dsimp only [L]; ring
    _ = r := by rw [hunit, one_mul]
  have h₁ : L*(1-thickness κ) = κ*r := by rw [mul_sub, mul_one, hmul]; dsimp only [L]; ring
  have h₂ : L*(1+thickness κ) = κ*r+2*r := by rw [mul_add, mul_one, hmul]; dsimp only [L]; ring
  change _ = exteriorCost S (L • ball 0 (1-thickness κ)) (L • ball 0 (1+thickness κ))
  rw [smul_ball hL.ne', smul_ball hL.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hL, h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
