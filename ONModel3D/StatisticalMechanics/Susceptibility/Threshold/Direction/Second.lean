module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Resample

/-! Restart the odd estimate at the intermediate wall of radius 2Ks.
Its input is small in the free reference there. The intermediate
magnetic scale then cancels exactly. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Synchronous (Reading)
open Determinant (predict)
open Planar.Scaling.Thermal.Detect (prediction prediction_nonneg freeCube wall_dependsOn
  prediction_resample)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {β : ℝ} {ν : Law} {b : Bool} {d : Fin 3}
  {s n : ι → ℕ} {B : ι → Reading}

theorem intermediate_top (hs : ∀ᶠ i in l, 0 < s i) :
    Tendsto (fun q : ℕ × ι => 2*q.1*s q.2) (atTop.curry l) atTop := by
  refine tendsto_atTop.mpr fun a => eventually_curry_iff.mpr ?_
  filter_upwards [eventually_ge_atTop a] with k hk
  exact hs.mono fun i hi => (by omega : a ≤ 2*k).trans (Nat.le_mul_of_pos_right _ hi)

/-- A small normalized prediction at radius 2Ks forces a small prediction
at every terminal radius n with n/s tending to infinity. -/
theorem WallPower.second [NonGaussian.IsBoundaryPhase β]
    (hm : WallPower β ν b) (hν : IsFreeBoundaryState β ν)
    (hs : ∀ᶠ i in l, 0 < s i) (hn : ∀ K : ℕ, ∀ᶠ i in l, K * s i ≤ n i)
    (hsig : ∀ᶠ i in l, Signed b d (B i))
    (hx : ∀ᶠ q : ℕ × ι in atTop.curry l, DependsOn (B q.2) (box (2*q.1*s q.2) : Set Site))
    (ht : Tendsto (fun q : ℕ × ι => moment (freeCube β (2*(2*q.1*s q.2))) 6
        (predict β (box (2*q.1*s q.2-1)) (B q.2)) / weight ν b (s q.2) (2*q.1*s q.2))
      (atTop.curry l) (𝓝 0)) :
    Tendsto (fun i => prediction β (B i) (n i) / weight ν b (s i) (n i)) l (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := hm
  let r (q : ℕ × ι) := 2*q.1*s q.2
  have hr : Tendsto r (atTop.curry l) atTop := intermediate_top hs
  have hfar : ∀ᶠ q : ℕ × ι in atTop.curry l, 2 * r q ≤ n q.2 := by
    rw [eventually_curry_iff]
    exact .of_forall fun K => (hn (2*(2*K))).mono fun _ hi => (Nat.mul_assoc ..).symm.trans_le hi
  have hinner : ∀ᶠ q : ℕ × ι in atTop.curry l, 0 < s q.2 ∧ Signed b d (B q.2) :=
    eventually_curry_iff.mpr (.of_forall fun _ => hs.and hsig)
  have hsmall := ht.const_mul C
  rw [mul_zero] at hsmall
  have hzero : Tendsto (fun q : ℕ × ι =>
      prediction β (B q.2) (n q.2) / weight ν b (s q.2) (n q.2)) (atTop.curry l) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ =>
      div_nonneg (prediction_nonneg ..) (weight_nonneg ..)) ?_ hsmall
    filter_upwards [hr.eventually hc,hr.eventually_gt_atTop 0,hfar,hinner,hx]
      with q hq hr' hfar' hi hx'
    let Y := predict β (box (r q-1)) (B q.2)
    have hY : DependsOn Y (box (r q) : Set Site) :=
      (wall_dependsOn (β := β) hr' (B q.2).continuous.measurable hx').mono
        (Finset.coe_subset.mpr Finset.sdiff_subset)
    have hb := hq d Y (hi.2.predict hx' β _) hY _ hfar'
    have he : prediction β Y (n q.2) = prediction β (B q.2) (n q.2) :=
      prediction_resample (.of_continuous (B q.2).continuous) (by omega : r q-1 < n q.2)
    rw [he] at hb
    have hp := weight_pos hν b hi.1 hr'
    have hn' := weight_pos hν b hi.1 (by omega : 0 < n q.2)
    refine (div_le_iff₀ hn').mpr (hb.trans_eq ?_)
    change _ = C * (moment (freeCube β (2*r q)) 6 Y / weight ν b (s q.2) (r q)) *
      weight ν b (s q.2) (n q.2)
    rw [← weight_mul hν b (s q.2) (n q.2) hr']
    field_simp
  exact fun _ he => (eventually_curry_iff.mp (hzero.eventually he)).exists.choose_spec

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
