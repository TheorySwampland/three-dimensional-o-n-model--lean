module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Bound.Fresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Draw

/-! The degree reserved for the opposite endpoint pays for precisely
the extra positive legs in its draw. Its coefficient vector multiplies
the error by at most twice its size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Filter
open Cloud (Stage cluster)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble Budget Band size)
open Replica.Free (Legs)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}
    {D : Ensemble} {k d : ℕ} {v w : ℝ × ℝ} {V W : Bool → ℝ × ℝ} {E L : ℝ}

theorem Result.left (h : Result Q A S D false 0 (k+k+2+d) v V E L) (w : ℝ × ℝ) (p : Bool) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → P.length + N.length ≤ d →
      |both p D ν z k v w a P N - pair ν z (useStack p S) k (V p) w a P N| ≤
        2 * size w * E := by
  filter_upwards [h.opposite p] with a ha P N hc hd
  rw [both_left, pair_left]
  exact combine_bound w fun i j hij => ha (i := i) (j := j) hc (by omega)

theorem Result.right (h : Result Q A S D true k (2+d) w W E L) (v : ℝ × ℝ) (p : Bool) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → P.length + N.length ≤ d →
      |both p D ν z k v w a P N - pair ν z (useStack p S) k v (W p) a P N| ≤
        2 * size v * E := by
  filter_upwards [h.opposite p] with a ha P N hc hd
  rw [both_right, pair_right]
  exact combine_bound v fun i j hij => ha (i := i) (j := j) hc (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
