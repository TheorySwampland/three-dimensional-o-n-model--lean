module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Base.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Rotation.Swap
import Mathlib.MeasureTheory.Group.Integral

/-! At the empty word the first response is exactly the loss. In the
third response a quarter turn cancels all odd terms, leaving the product
of the three losses and nonnegative second harmonic contributions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Endpoint.Fold (law second continuous_second)
open Endpoint.Fold.Base

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem scan_probe (w r : I → ℝ) (p : XY.Charge I) :
    scan g (probe w) r p [] = loss w r * scan g 1 r p [] := by
  have h := scan_swap g w 0 1 r p [] []
  rw [scan_reward_nil, scan_reward_nil] at h
  linarith only [h]

private theorem triple_turn (ρ a b c x y z u v w : ℝ) :
    ρ * ((a + x * u) * (b + y * v) * (c + z * w)) +
    ρ * ((a + x * -u) * (b + y * -v) * (c + z * -w)) =
      2 * (a * b * c * ρ + x * y * c * (ρ * (u * v)) +
        x * z * b * (ρ * (u * w)) + y * z * a * (ρ * (v * w))) := by
  ring

/-- All three sites may coincide. Each surviving pair is multiplied
by a nonnegative loss at the third site. -/
theorem scan_triple {r : I → ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (p : XY.Charge I) (i j k : I) :
    (1 - r i ^ 2) * (1 - r j ^ 2) * (1 - r k ^ 2) * scan g 1 r p [] ≤
      scan g (fun _ y => (1 - 2 * y i ^ 2) * (1 - 2 * y j ^ 2) * (1 - 2 * y k ^ 2)) r p [] := by
  let b (a : I) := r a ^ 2
  let d (a : I) := 1 - b a
  let U (z : Sample I) := density g r p z *
    ((1 - 2 * second r z i ^ 2) * (1 - 2 * second r z j ^ 2) * (1 - 2 * second r z k ^ 2))
  let V (z : Sample I) := d i * d j * d k * density g r p z
  let T (a b' c : I) (z : Sample I) :=
    b a * b b' * d c * (density g r p z * (re (z.2 a ^ 2) * re (z.2 b' ^ 2)))
  have he (z : Sample I) : U z + U (turn I * z) =
      2 * (V z + T i j k z + T i k j z + T j k i z) := by
    simp only [U, turn_density, probe_eq, turn_double]
    exact triple_turn _ _ _ _ _ _ _ _ _ _
  have hc (a : I) : Continuous (fun z => 1 - 2 * second r z a ^ 2) :=
    continuous_const.sub (continuous_const.mul
      (((continuous_apply a).comp (continuous_second r)).pow 2))
  have hU : Continuous U :=
    (continuous_density g r p).mul (((hc i).mul (hc j)).mul (hc k))
  have hi : Integrable U (law I) := hU.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht : Integrable (fun z => U (turn I * z)) (law I) :=
    (hU.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hV : Integrable V (law I) :=
    (continuous_const.mul (continuous_density g r p)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hT (a b' c : I) : Integrable (T a b' c) (law I) := by
    have hx (l : I) : Continuous (fun z : Sample I => re (z.2 l ^ 2)) :=
      continuous_re.comp (((continuous_apply l).comp continuous_snd).pow 2)
    exact (continuous_const.mul ((continuous_density g r p).mul
      ((hx a).mul (hx b')))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpos (a b' c : I) : 0 ≤ ∫ z, T a b' c z ∂law I := by
    unfold T
    rw [integral_const_mul]
    have hd : 0 ≤ d c := sub_nonneg.mpr (pow_le_one₀ (h0 c) (h1 c))
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hd)
      (integral_double_pair_nonneg g h0 p a b')
  have hr : (∫ z, U (turn I * z) ∂law I) = ∫ z, U z ∂law I :=
    integral_mul_left_eq_self (μ := (product I).prod (product I)) U (turn I)
  have h := integral_add hi ht
  simp only [he, integral_const_mul, hr] at h
  have hA : Integrable (fun z => V z + T i j k z) (law I) := hV.add (hT i j k)
  have hB : Integrable (fun z => V z + T i j k z + T i k j z) (law I) := hA.add (hT i k j)
  rw [integral_add hB (hT j k i), integral_add hA (hT i k j), integral_add hV (hT i j k)] at h
  rw [scan_one, scan_nil, ← integral_const_mul]
  change (∫ z, V z ∂law I) ≤ ∫ z, U z ∂law I
  linarith only [h, hpos i j k, hpos i k j, hpos j k i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
