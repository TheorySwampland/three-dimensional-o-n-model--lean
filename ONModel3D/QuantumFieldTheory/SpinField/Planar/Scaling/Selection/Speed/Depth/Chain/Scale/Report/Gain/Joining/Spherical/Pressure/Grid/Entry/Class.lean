module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Average

/-! Preserve both the physical support and the common terminal class.
Only class equality, not a chosen ordering of indistinguishable legs,
is used in the averaging identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (mirror mirror_twice)
open Pressure.Convolution (Carried lift reversal reversal_lift)
open Reflected (reflect)
open Polarity (neg)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u s r δ B : ℝ}
    {n b k : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (T : U →L[ℝ] U) (f : Finset (Cell n) → (Cell n → U) → N Graph)

set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 150000

local notation "turn" => Orientation.low n U
local notation "σ" => Projection.bundle (fun _ : Cell n => T)
local notation "X" => (Cell n → U)
local notation "θ" => (1/(n:ℝ))

theorem supported {x : X}
    (h : ∀ y, Carried (M.Valid Cell.center s i) (f i y))
    (hm : ∀ y, Carried (M.Valid Cell.center s (mirror i)) (f (mirror i) y)) :
    Carried (M.Valid Cell.center s i) (average T f i x) := by
  have hh (j : Finset (Cell n)) (y : X)
      (hv : ∀ z, Carried (M.Valid Cell.center s j) (f j z)) :
      Carried (M.Valid Cell.center s j) (inside T f j y) := by
    refine ((hv y).add (Carried.of_fixed ?_)).smul _
    rw [Reflected.project_neg,(hv _).fixed]
  refine ((hh i x h).add (Carried.of_fixed ?_)).smul _
  have he := Reflected.project_reflect M s (mirror i) (inside T f (mirror i) ((turn) x))
  change Reflected.project M Cell.center s (mirror (mirror i)) _ = _ at he
  rw [mirror_twice,(hh _ _ hm).fixed] at he
  exact he

private theorem half {V : Type} [AddCommGroup V] [Module ℝ V] (z : V) :
    (2:ℝ)⁻¹ • (z+z) = z := by
  rw [← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem projected (M : Model F) (hs : 0 < s) (r : ℝ)
    (i : Finset (Cell n)) (x : X)
    (h : lift M hs r (neg (f i ((σ) x))) = lift M hs r (f i x))
    (hm : lift M hs r (neg (f (mirror i) ((σ) ((turn) x)))) =
      lift M hs r (f (mirror i) ((turn) x)))
    (ht : lift M hs r (reflect (f (mirror i) ((turn) x))) = lift M hs r (f i x)) :
    lift M hs r (average T f i x) = lift M hs r (f i x) := by
  rw [average,map_smul,map_add,← reversal_lift,inside,inside,map_smul,map_smul,
    map_add,map_add,h,hm,half,half,reversal_lift,ht,half]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
