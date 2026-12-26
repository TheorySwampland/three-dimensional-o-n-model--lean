module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Lift

/-! All three packets are sampled at the selected stage. After
localizing their supports, the fixed-word inequalities pass through
the original endpoint averages and the positive channel weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test

open Collision Filter
open Return (Tail)
open Cloud (Stage spot smooth_spot)
open Collision.Ring (Stack)
open Collision.Projection (Reading full field positive)
open Collision.Probe (Ends extra map_full map_field fold_le draw_le combine_le)
open Replica.Free (Legs)
open Pole (remote tip)

theorem endpoint (U : Tail) (k : ℕ) (R : ℝ) (W : Peak.Windows) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ i j l : Legs,
      i.length = 2 → (∀ b ∈ i, b.2 ∈ (spot 0 a).support) →
      j.length = 2*k+2 → (∀ b ∈ j, b.2 ∈ (spot tip a).support) →
      l.length = 2*(k+2) → (∀ b ∈ l, b.2 ∈ (spot (remote R) a).support) →
      Ends W R c a.2 k (i ++ j) l := by
  filter_upwards [((smooth_spot 0).mono (cluster_le U)).located c hc,
    ((smooth_spot tip).mono (cluster_le U)).located c hc,
    ((smooth_spot (remote R)).mono (cluster_le U)).located _ W.pos]
    with a hx hy hu i j l hi hI hj hJ hl hL
  refine ⟨?_, fun b hb => (hu _ (hL b hb)).le, ?_, hl⟩
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact ⟨false,(hx _ (hI b h)).le⟩
    · exact ⟨true,(hy _ (hJ b h)).le⟩
  · rw [List.length_append, hi, hj]
    omega

variable (U : Tail) (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (R : ℝ) (W : Peak.Windows)
    {c : ℝ} (hc : 0 < c)
include hc

theorem lift_full :
    ∀ᶠ a in (stage U : Filter Stage), ∀ (L : Reading →ₗ[ℝ] ℝ) (C : ℝ),
      (∀ P N : Legs, Ends W R c a.2 k P N → L (extra ν z S a.2 P N) ≤ C) →
      L (full ν z S k R a) ≤ C := by
  filter_upwards [endpoint U k R W hc] with a ha L C he
  rw [map_full, Projection.applyWord]
  exact fold_le (Cloud.cube_prob ..) fun l hl hL =>
    fold_le (Cloud.cube_prob ..) fun i hi hI =>
      fold_le (Cloud.cube_prob ..) fun j hj hJ =>
        he _ _ (ha i j l hi hI hj hJ hl hL)

theorem lift_field {M : ℝ} (v w : ℝ × ℝ) (hv : positive v) (hw : positive w)
    (hv' : Evolution.size v ≤ M) (hw' : Evolution.size w ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ (L : Reading →ₗ[ℝ] ℝ) (C : ℝ), 0 ≤ C →
      (∀ P N : Legs, Ends W R c a.2 k P N → L (extra ν z S a.2 P N) ≤ C) →
      L (field ν z S k R v w a) ≤ 2*M*(2*M*C) := by
  have hM : 0 ≤ M := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hv'
  filter_upwards [endpoint U k R W hc] with a ha L C hC he
  rw [map_field]
  refine fold_le (Cloud.cube_prob ..) fun l hl hL => ?_
  unfold Coupled.product
  refine combine_le hv hv' (by positivity) fun i j hij =>
    combine_le hw hw' hC fun r s hrs =>
      draw_le (Cloud.cube_prob ..) fun p hp hP =>
        draw_le (Cloud.cube_prob ..) fun q hq hQ => ?_
  exact he _ _ (ha p q l (hp.trans hij) hP (hq.trans hrs) hQ hl hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test
