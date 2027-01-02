module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Primitive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the physical shell functional with the centered template observation on the corresponding dilated annulus. The integral bound is simultaneous over every coefficient of the jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input

open Critical Network Network.Flow Finset MeasureTheory PowerSeries
open WordJet (Direction testNorm)
open Flow.Mark (Space Book Leg token)
open Lag.Puncture.Tile (address)
open QFTInfra.Foundation (Point)
open Lag.Endcap
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Frame κ) (N : Tuning κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (s j : ℕ) (x y : X) (g : Sphere) (w : Multiset Leg)


variable (i : Fin F.ends.count)
local notation "U₀" => sphere F N mark U V s j x y
local notation "X₀" => Flow.Mark.word Direction (Flow.Pattern.at (F.ends.inner i) F.ends.unit g)

theorem response (n : ℕ) (c : Site) :
    product F mark U V s j x y (Book.sphere F.ratio g (n+1)) (batch F g i) c =
      Decay.response F mark U V s j x y g.2 i c := by
  unfold product
  dsimp only [Book.sphere]
  rw [positions,stamped,denominator]
  rfl

theorem physical (n k : ℕ) :
    coeff k (U₀ (Book.sphere F.ratio g (n+1)) X₀) =
      ∫ z in Decay.shell F N g.2 n, Decay.column F mark U V s j x y g.2 i k z := by
  have hv : U₀ (Book.sphere F.ratio g (n+1)) X₀ =
      value F N mark U V s j x y (Book.sphere F.ratio g (n+1)) (batch F g i) :=
    Cut.Free.functional_finset _ (leg F g i) univ
  rw [hv,coefficient,region_eq]
  simp only [response,Decay.column]

theorem plain (n k : ℕ) {E : ℝ}
    (h : ∀ k' ≤ k, (∫ z in Decay.shell F N g.2 n,
      |Decay.column F mark U V s j x y g.2 i k' z|) ≤ E) :
    testNorm k 1 (U₀ (Book.sphere F.ratio g (n+1)) X₀) ≤ ((k:ℝ)+1) * E := by
  rw [Screen.norm_sum]
  refine (sum_le_sum (s := range (k+1)) (g := fun _ => E) ?_).trans_eq ?_
  · intro k' hk
    rw [physical]
    exact abs_integral_le_integral_abs.trans (h k' (mem_range_succ_iff.mp hk))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
