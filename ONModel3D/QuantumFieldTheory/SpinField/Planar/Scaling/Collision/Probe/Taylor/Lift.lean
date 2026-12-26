module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Algebra
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Raw.Draw

/-! A bound on the difference of two readings passes through signed
endpoint coefficients. Taking their absolute sizes after subtracting
preserves the common first-order term at every sampled word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter
open Cloud (Stage cluster)
open Collision.Ring (Stack)
open Collision.Projection (Reading main scaleReading coefficient unit)
open Collision.Evolution (draw size)
open Replica.Free (Dose Legs)

private theorem draw_diff {x y : Dose} (hx : Cloud.Prob x) (hy : Cloud.Prob y)
    {F G : Legs → Legs → ℝ} {i j l m : ℕ} {E : ℝ}
    (he : ∀ p q : Legs, p.length = i+j → q.length = l+m →
      (∀ u ∈ p, u.2 ∈ x.support) → (∀ u ∈ q, u.2 ∈ y.support) → |F p q - G p q| ≤ E) :
    |draw x i j (fun p => draw y l m (F p)) - draw x i j (fun p => draw y l m (G p))| ≤ E := by
  simpa only [draw, Cloud.sample_sub] using
    Coupled.draw_bound hx hy (F := fun p q => F p q - G p q) he

theorem lift_difference (ν : State) (z : UnitFn) (Δ : ℝ) (S H : Stack) (k : ℕ)
    {R : ℝ} (hr : 0 < R) (W : Peak.Windows) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ (v w : ℝ × ℝ) (L J : Reading →ₗ[ℝ] ℝ) (E : ℝ),
      (∀ P N : Legs, Ends W R W.r a.2 k P N →
        |L (extra ν z S a.2 P N) - J (extra ν z H a.2 P N)| ≤ E) →
      |L (main ν z Δ S k R v w a) - J (main ν z Δ H k R v w a)| ≤
        coefficient k / unit Δ R k * (2 * size v * (2 * size w * E)) := by
  have hs := div_pos (Projection.coefficient_pos k) (Projection.unit_pos Δ hr k)
  filter_upwards [endpoint k R W W.pos] with a ha v w L J E he
  unfold main scaleReading
  rw [map_scale, map_scale, map_field, map_field]
  rw [← mul_sub, abs_mul, abs_of_pos hs]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  refine Projection.fold_bound (Cloud.cube_prob ..) fun l hl hL => ?_
  refine Coupled.product_bound v w fun i j r s hij hrs => ?_
  refine draw_diff (Cloud.cube_prob ..) (Cloud.cube_prob ..) fun p q hp hq hP hQ => ?_
  exact he _ _ (ha p q l (hp.trans hij) hP (by omega) hQ hl hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
