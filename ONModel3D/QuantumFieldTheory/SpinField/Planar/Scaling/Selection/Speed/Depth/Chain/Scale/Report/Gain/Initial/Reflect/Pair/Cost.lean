module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two old free cubes sit inside the free cube of the whole pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Word Sensor)
open Recovery.Letter.Restart (Repeated)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Carrier.Spin (cellValue)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {f g a : (Site → A) → ℝ} {r u l s t ℓ : ℕ} {x y z : Site}
    {ν : ProbabilityMeasure Ω} {P : Sensor A 0 ℓ} {p : Letters A}
    {κ δ H U V : ℝ}

theorem distant_cubes (ℓ : ℕ) (hd : 4*((s:ℝ)+t) < dist x y) :
    Disjoint (Wall.cube (width ℓ • x) (width ℓ*s)) (Wall.cube (width ℓ • y) (width ℓ*t)) := by
  apply separate
  rw [contactTile_dist (width_pos ℓ),← dist_eq_norm]
  push_cast
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hd (Nat.cast_pos.mpr (width_pos ℓ)))
  ring

theorem distant_sites (hd : 4*((s:ℝ)+t) < dist x y) :
    Disjoint (moveBox x (box s)) (moveBox y (box t)) :=
  separate (by linarith only [hd,Nat.cast_nonneg (α := ℝ) s,Nat.cast_nonneg (α := ℝ) t])

theorem within (ℓ : ℕ) (hd : ‖x‖ + 4*(s:ℝ) ≤ 4*r) :
    Wall.cube (width ℓ • x) (width ℓ*s) ⊆ box (4*(width ℓ*r)) := by
  apply inside_move
  rw [norm_site_smul (width_pos ℓ)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (width ℓ))]

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem Endpoints.distance (h : Endpoints P l s U f) : 4*((s:ℝ)+s) < dist 0 (pole l) := by
  rw [dist_zero_left,pole_norm]
  have h₀ : 64*((s:ℝ)+1) ≤ l := by exact_mod_cast h.room
  linarith only [h₀,Nat.cast_nonneg (α := ℝ) s]

/-- The free charge of the whole pair is quadratic in the old one. -/
theorem Endpoints.cost (h : Endpoints P l s U f) (hc : Wall.Cuts ν H) :
    Wall.cost 0 (width ℓ*(8*l)) (cellValue P f) ≤ H^2 * U^2 := by
  obtain ⟨g,j,hg,hj,hfj⟩ := h.old
  have hdis := distant_sites h.distance
  have hmono (σ : Ω) : cellValue P f σ ≤ cellValue P g σ * cellValue P j σ :=
    (h.read.value_mono (hg.read.mul hj.read) hfj P σ).trans_eq
      (hg.read.value_mul hj.read hdis P σ)
  have hprod := (hc.pair hg.pos hj.pos (distant_cubes ℓ h.distance) hg.localize hj.localize).2
  have h₀ : 64*((s:ℝ)+1) ≤ l := by exact_mod_cast h.room

  have h₁ : 0 + 4*(s:ℝ) ≤ 4*((8*l:ℕ):ℝ) := by
    push_cast
    linarith only [h₀,Nat.cast_nonneg (α := ℝ) s]
  have h₂ : ‖pole l‖ + 4*(s:ℝ) ≤ 4*((8*l:ℕ):ℝ) := by
    rw [pole_norm]
    push_cast
    linarith only [h₀,Nat.cast_nonneg (α := ℝ) s]
  rw [Wall.cost,Wall.zero_box]
  refine (integral_mono ((h.read.value_bounded P).integrable _)
    (((hg.read.value_bounded P).mul (hj.read.value_bounded P)).integrable _) hmono).trans ?_
  refine (hprod _ (within ℓ (x := 0) (by rw [norm_zero]; exact h₁)) (within ℓ h₂)).trans ?_
  rw [pow_two U]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hg.cost hj.cost hj.localize.cost_nonneg hg.nonneg) (sq_nonneg _)

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
