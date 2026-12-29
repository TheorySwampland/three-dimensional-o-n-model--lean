module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Secant
import Mathlib.Analysis.Convex.Continuous

/-! The variable finite arm is jointly measurable in length and time.
The same local bound controls both charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

theorem measurable_arm (hs : StripEntropy S M) (hv : 0 < v) :
    Measurable (arm S v) := by
  have hm := secant_measurable hs unitMask (angleMask_add _) hv
  simp only [Saturation.armSecant, angleMask_one, armLimit_one hs (exp_pos _) hv.le] at hm
  rw [show arm S v = (fun t => Tube.arm S v t / v) from rfl]
  simpa only [Tube.arm,mul_comm v] using hm

set_option maxHeartbeats 450000 in
theorem measurable_short_arm (hs : StripEntropy S M) (hn : 2 ≤ n) (L : ℝ) :
    Measurable (fun p : ℝ × ℝ => arm S (shortSide n L p.1) p.2) := by
  let u (v : Ioi (0:ℝ)) := arm S v
  have hu : Measurable (Function.uncurry u) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun t => ?_)
      (fun v => measurable_arm hs v.2)
    have hc : ContinuousOn (fun v => Tube.arm S v t) (Ioi 0) := by
      simpa only [interior_Ici] using (Tube.arm_concave hs t).continuousOn_interior
    change Continuous (fun i : Ioi (0:ℝ) => Tube.arm S i.1 t / i.1)
    exact hc.domRestrict.div continuous_subtypeVal (fun i => i.2.ne')
  let a (z : ℝ) : Ioi (0:ℝ) := ⟨shortSide n L z,(shortSide_valid hn _ _).1⟩
  have ha : Measurable a := (shortSide_measurable _ _).subtype_mk
  have hp : Measurable (fun p : ℝ × ℝ => (a p.1,p.2)) :=
    (ha.comp measurable_fst).prodMk measurable_snd
  change Measurable (Function.uncurry u ∘ fun p : ℝ × ℝ => (a p.1,p.2))
  exact hu.comp hp

def lowerCost (S : Finset Sweep.Site → ℝ) (n : ℕ) (L z s : ℝ) :=
  8 * arm S (shortSide n L z) s + 8 * (n:ℝ) ^ (1/4:ℝ) * moment S s

theorem lowerCost_measurable (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hn : 2 ≤ n) (L : ℝ) : Measurable (Function.uncurry (lowerCost S n L)) :=
  ((measurable_short_arm hs hn L).const_mul 8).add
    (((moment_measurable hs hf).comp measurable_snd).const_mul _)

theorem lowerCost_nonneg (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hn : 2 ≤ n) (L z s : ℝ) : 0 ≤ lowerCost S n L z s :=
  add_nonneg (mul_nonneg (by norm_num) (arm_bounds hs (shortSide_valid hn L z).1 s).1)
    (mul_nonneg (by positivity) (moment_bound hs hf s).1)

theorem lowerCost_le (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hn : 2 ≤ n) {A δ B : ℝ} (hA : 1 ≤ A)
    (hb : ∀ t, (∫ s in Potential.band k, moment S (t+s)) ≤ B)
    (ha : Leakage.ArmBound S k t L A δ) {z : ℝ} (hz : z ∈ Ioo 0 L) :
    (∫ s in Potential.band k, lowerCost S n L z (t+z+s)) ≤
      8 * (A * kernel n L z + δ) + 8 * (n:ℝ)^(1/4:ℝ) * B := by
  have hv := shortSide_valid hn L z
  have hi := arm_integrable hs hv.1 (t+z) k
  have hj := bounded_integrable hs (moment_measurable hs hf) (moment_bound hs hf) (t+z) k
  unfold lowerCost
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left (hb _) (by positivity))
  exact (ha z (Ioo_subset_Icc_self hz) _ hv).trans (add_le_add
    (mul_le_mul_of_nonneg_left (kernel_le hn hz.2) (zero_le_one.trans hA)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
