module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Resample.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Path

/-! Average over the interior using the common radial cap throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Resample

open StatisticalMechanics MeasureTheory NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Band
open Stress.Fixed.Gap.Arm.Band.Path
open Stress.Fixed.Gap.Arm.Band.Bridge

variable {r : Region} {δ : ℝ} {l : Schedule}
    (d : ℝ) (τ : BondState (D r)) (u : Pattern 2 (D r))

theorem continuous_weighted (E : Finset (Table r)) : Continuous (weighted d τ E) :=
  continuous_finsetSum _ fun _ _ => Expansion.continuous_joint _ _

private theorem at_cap (v : Pattern 2 (A r)) :
    rates d (restrict τ) u v = (inner (restrict τ)).rates (Path.rate (model (restrict τ) u))
      (fun x => d * angle (S r) (T r) v x) := by
  funext e
  unfold rates coupling Network.rates
  ring

theorem continuous_value (p : Requests (A r)) : Continuous (value d τ u p) := by
  unfold value
  simp only [at_cap]
  exact ((inner (restrict τ)).continuous_partition p).comp
    (((inner (restrict τ)).continuous_rates _).comp
      (continuous_pi fun x => continuous_const.mul (continuous_angle _ _ x)))

theorem value_integral (p : Requests (A r)) :
    (∫ v, value d τ u p v ∂reference 2 (A r)) =
      sum (model (restrict τ) u) (fun _ => d) p := by
  simp only [value, at_cap, sum, avg, graph_model]

def average (E : Finset (Table r)) : ℝ :=
  ∫ v : Pattern 2 (A r), weighted d τ E (refill (interior r) u v) ∂reference 2 (A r)

theorem average_lower :
    fixed d τ u * sum (model (restrict τ) u) (fun _ => d) [] ≤
      average d τ u (trials r) * factor r := by
  rw [← value_integral, average, ← integral_const_mul, ← integral_mul_const]
  exact integral_mono
    ((continuous_const.mul (continuous_value d τ u [])).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    ((((continuous_weighted d τ (trials r)).comp (continuous_refill (interior r) u)).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
    (lower d τ u)

theorem average_upper {p : Requests (A r)}
    (hp : ∀ b, Central b → Links (localState τ b) l → (inner (restrict τ)).Pairs b p) :
    average d τ u (success τ l) * factor r ≤
      2 ^ count r.s r.L (recState τ) * fixed d τ u *
        sum (model (restrict τ) u) (fun _ => d) p := by
  rw [← value_integral, average, ← integral_const_mul, ← integral_mul_const]
  exact integral_mono
    ((((continuous_weighted d τ (success τ l)).comp (continuous_refill (interior r) u)).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul (continuous_value d τ u p)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (fun v => upper d τ u v hp)

theorem average_bound (h : Response (betaChi * d * d) (A r) (S r) (T r) δ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hl : ∀ a ∈ l, a.2.1 ∈ cubeWall r.s ∧ a.2.2 ∈ cubeWall r.L) :
    average d τ u (success τ l) ≤
      2 ^ count r.s r.L (recState τ) * (2*δ) ^ l.length * average d τ u (trials r) := by
  obtain ⟨p,hlen,ha,hb⟩ := requests τ hl
  have hp := Walk.bound h (disjoint r) hd.1 hδ (model (restrict τ) u)
    p ha _ (constant hd _ _ _)
  rw [hlen] at hp
  apply le_of_mul_le_mul_right _ (factor_pos r)
  refine (average_upper d τ u hb).trans ?_
  refine (mul_le_mul_of_nonneg_left hp
    (mul_nonneg (by positivity) (fixed_nonneg d τ u))).trans ?_
  rw [mul_assoc (_ * (2*δ) ^ l.length)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (average_lower d τ u) (by positivity))
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Resample
end
