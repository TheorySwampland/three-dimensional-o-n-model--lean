module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Shell
import Mathlib.Tactic.Positivity

/-! The initial order bound pays for an arbitrarily large
support weight once the letter multiplier has been fixed.
Only singleton terms contribute at degree one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

structure StartData (F : Frame κ) (u r : ℝ) (G : Type)
    [NormedAddCommGroup G] [NormedSpace ℝ G] (K : ℝ) where
  keep : Finset Site → Prop
  single : ∀ x, keep {x}
  column : ∀ X, keep X → G →L[ℝ] Space F u r X
  shell : ∀ X h, Start.Shell F u r X G (column X h) K

namespace StartData

variable (z : StartData F u r G K)

def terms (X : Finset Site) : FormalMultilinearSeries ℝ (ℝ × G) (Space F u r X) :=
  if h : z.keep X then (z.shell X h).series else 0

theorem order (X : Finset Site) (hn : n < X.card) : z.terms X n = 0 := by
  unfold terms
  split
  · exact (z.shell _ _).order _ hn
  rfl

theorem zero (X : Finset Site) : z.terms X 0 = 0 := by
  unfold terms
  split
  · exact (z.shell _ _).zero
  rfl

theorem bound (hA : 1 ≤ A) (hK : 0 < K) (n : ℕ) (X : Finset Site) :
    weight A X * ‖z.terms X n‖ ≤ (A*K)^n := by
  by_cases hn : n < X.card
  · rw [order z X hn,norm_zero,mul_zero]
    positivity
  rw [mul_pow]
  apply mul_le_mul (pow_le_pow_right₀ hA (show X.card-1 ≤ n by omega)) _
    (norm_nonneg _) (by positivity)
  unfold terms
  split
  · exact (z.shell _ _).bound n
  change ‖(0 : (ℝ × G) [×n]→L[ℝ] Space F u r X)‖ ≤ _
  rw [norm_zero]
  positivity

def expansion (hA : 1 ≤ A) (hK : 0 < K) : Expansion F u r A G :=
  ⟨A*K,one_pos.trans_le hA,mul_pos (one_pos.trans_le hA) hK,z.terms,z.bound hA hK,z.zero⟩

theorem first (hA : 1 ≤ A) (hK : 0 < K) {J : G →L[ℝ] Sheet Site (Mass F u)}
    (hj : ∀ x y, home x (z.column {x} (z.single x) y) = J y x) (y : G) :
    (z.expansion hA hK).series.terms 1 (fun _ => (0,y)) = (J y,0) := by
  apply Prod.ext
  · apply lp.ext
    funext x
    rw [Expansion.small]
    change home x (z.terms {x} 1 _) = J y x
    rw [terms,dite_eq_left (z.single x),(z.shell _ _).first,hj]
  apply lp.ext
  funext X
  rw [Expansion.large]
  change _ • z.terms X.val 1 _ = 0
  rw [z.order X.val X.property]
  exact smul_zero _

end StartData

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
