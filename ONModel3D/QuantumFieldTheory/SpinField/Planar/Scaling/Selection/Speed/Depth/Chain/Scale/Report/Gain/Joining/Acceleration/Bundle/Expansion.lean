module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Series

/-! Uniform estimates on each coefficient give a joint
analytic series on the whole layer, not merely pointwise
analyticity on fixed supports. -/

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

structure Expansion (F : Frame κ) (u r A : ℝ) (G : Type)
    [NormedAddCommGroup G] [NormedSpace ℝ G] where
  rate : ℝ
  positive : 0 < A
  scale : 0 < rate
  terms : ∀ X : Finset Site, FormalMultilinearSeries ℝ (ℝ × G) (Space F u r X)
  bound : ∀ n X, weight A X * ‖terms X n‖ ≤ rate^n
  zero : ∀ X, terms X 0 = 0

namespace Expansion

variable (e : Expansion F u r A G)

def series : Multi.Series G (Activity F u r) where
  terms n := assemble (fun X => e.terms X n) e.positive (pow_nonneg e.scale.le n) (e.bound n)
  zero := by
    apply ContinuousMultilinearMap.ext
    intro x
    apply Prod.ext
    · apply lp.ext
      funext i
      rw [assemble_small,e.zero]
      exact map_zero _
    apply lp.ext
    funext i
    rw [assemble_large,e.zero]
    exact smul_zero _
  cost := ⟨e.rate,e.scale,fun n => assemble_bound _ _ _ _⟩

theorem reading (hX : X.Nonempty) (n : ℕ) (y : Fin n → ℝ × G) :
    view F u r A X (e.series.terms n y) = e.terms X n y :=
  read_assemble (fun Z => e.terms Z n) e.positive (pow_nonneg e.scale.le n) (e.bound n) y hX

theorem small (n : ℕ) (y : Fin n → ℝ × G) (x : Site) :
    (e.series.terms n y).1 x = home x (e.terms {x} n y) := rfl

theorem large (n : ℕ) (y : Fin n → ℝ × G) (X : SupportIndex) :
    (e.series.terms n y).2 X = weight A X.val • e.terms X.val n y := rfl

theorem evaluation (hX : X.Nonempty) (t : ℝ) (y : G)
    (hy : ‖(t,y)‖ₑ < e.series.terms.radius) :
    view F u r A X (e.series.run t y) = (e.terms X).sum (t,y) := by
  have hm : (t,y) ∈ Metric.eball 0 e.series.terms.radius := by simpa using hy
  have h := (e.series.terms.hasSum hm).mapL (view F u r A X)
  simp only [reading e hX] at h
  exact h.tsum_eq.symm

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
