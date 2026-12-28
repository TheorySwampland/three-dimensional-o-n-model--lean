module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Signal

/-! Invariance propagates forward by contraction. The midpoint
inequality gives the reverse step from time a to time 2a/3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology
open Selection.Threshold (Fiber)
open Delete.Exterior (PointField planeSignal time_order radius_limit)
open Cross.Primary (point)

variable {ι : Type*} {l : Filter ι} {N p : ι → ℕ} {P : Fiber} {A : Frame P l}
  {K : Family N Axial.width} {ξ : ℝ → P.E} {a b d : ℝ}

theorem raw (d : ℝ) (K : Family N Axial.width) (p : ι → ℕ) (z : ℕ × ι) :
    planeSignal d K p z = wave (p z.2) (point d K z.1 z.2) := by
  rw [point,Mixing.wave_smul]
  rfl

theorem below_one (d : ℝ) (K : Family N Axial.width) (j : ℕ) (i : ι) :
    DependsOn (point d K j i) (Stiffness.Markov.lower 2 1) := by
  have hs := Cross.below (le_rfl : 1 ≤ (1:ℕ)) (K j i)
  intro σ τ he
  exact congrArg (Axial.width j ^ (-d) * ·) (hs he)

variable (h : PointField A ξ d K) (hn : Tendsto N l atTop)
include h hn

theorem advance (ha : 0 < a) (hb : a < b) (hf : Fixed A (ξ a)) : Fixed A (ξ b) := by
  have hp := radius_limit hn ha
  have hq := radius_limit hn (ha.trans hb)
  apply (fixed h (ha.trans hb) hq).mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (eventually_curry_iff.mpr (.of_forall fun j => ?_)) ((fixed h ha hp).mp hf)
  filter_upwards [(time_order hn hp hq hb).1,
    ((tendsto_nat_floor_mul_atTop _ ha).comp hn).eventually_ge_atTop 1] with i hi hi'
  rw [raw,raw]
  exact later (below_one ..) hi' hi.le

theorem retreat (ha : 0 < a) (hf : Fixed A (ξ a)) : Fixed A (ξ (2/3*a)) := by
  let p (i : ι) := ⌊a/3*N i⌋₊
  have hs : 0 < a/3 := by positivity
  have hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 (a/3)) := radius_limit hn hs
  have h₂ : Tendsto (fun i => ((2*p i:ℕ):ℝ)/N i) l (𝓝 (2/3*a)) := by
    rw [show 2/3*a = 2*(a/3) by ring]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hp.const_mul 2
  have h₃ : Tendsto (fun i => ((3*p i:ℕ):ℝ)/N i) l (𝓝 a) := by
    have hu := hp.const_mul 3
    rw [show 3*(a/3) = a by ring] at hu
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hu
  have ht := ((fixed h ha h₃).mp hf).const_mul (2*(‖ξ (a/3)‖+1))
  rw [mul_zero] at ht
  have hm : Tendsto (fun z => defect (planeSignal d K (fun i => 2*p i) z)^2)
      (atTop.curry l) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ ht
    have hh : ∀ᶠ z : ℕ × ι in atTop.curry l, 2 ≤ p z.2 :=
      eventually_curry_iff.mpr (.of_forall fun _ =>
        ((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually_ge_atTop 2)
    filter_upwards [hh,bounded h hs hp] with z hz hb
    apply le_trans _ (mul_le_mul_of_nonneg_right hb dist_nonneg)
    rw [raw,raw,raw]
    exact middle (below_one ..) hz
  apply (fixed h (by positivity) h₂).mpr
  simpa only [defect,Real.sqrt_zero,Real.sqrt_sq dist_nonneg]
    using hm.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
