module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Table
import Mathlib.Tactic.Linarith

/-! # The arm on a fixed ultrafilter of radii

The unit test bounds every fixed length. The secant at the target
length then controls each perturbation, even along the original filter.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open MeasureTheory Filter Set

open scoped Topology
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open Window.Pulse

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem arm_limit (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ) (U : Ultrafilter ℕ) :
    ∃ e : ℝ → ℝ, (∀ v > 0, 0 ≤ e v) ∧ AntitoneOn (fun v => e v / v) (Ioi 0) ∧
      ∀ {v : ℝ}, 0 < v → ∀ w : ℕ → ℝ, Tendsto w U (𝓝 v) →
        Tendsto (fun i => Tube.arm (Plane.entropy ν) (w i) (t i)) U (𝓝 (e v)) := by
  have hs := Plane.strip hν
  let F (v : ℝ) (i : ℕ) := Tube.arm (Plane.entropy ν) v (t i)
  let e (v : ℝ) := limUnder U (F v)
  obtain ⟨K,_,hk⟩ := Contact.unit hν
  have order (i : ℕ) : OrderedArm (fun v => F v i / v) :=
    OrderedArm.of_concave (e := fun v => F v i) (by simp [F,Tube.arm])
      (Tube.arm_mono hs (t i)) (Tube.arm_concave hs (t i))
  have hn (v : ℝ) (hv : 0 < v) (i : ℕ) : 0 ≤ F v i :=
    by simpa only [zero_mul] using (le_div_iff₀ hv).mp ((order i).nonneg v hv)
  have fixed (v : ℝ) (hv : 0 < v) : Tendsto (F v) U (𝓝 (e v)) := by
    have hu (i : ℕ) : F v i ∈ Icc (0:ℝ) (K + dist v 1 * K) := by
      refine ⟨hn v hv i,?_⟩
      have hd := Arm.variation hs (t i) zero_lt_one hv
      rw [Real.dist_eq,div_one] at hd
      have ht := mul_le_mul_of_nonneg_left (hk (t i)) (show 0 ≤ dist v 1 from dist_nonneg)
      unfold F
      linarith only [hk (t i),hd,ht,le_abs_self
        (Tube.arm (Plane.entropy ν) v (t i) - Tube.arm (Plane.entropy ν) 1 (t i))]
    have hu' : ∀ᶠ i in U, F v i ∈ Icc (0:ℝ) (K + dist v 1 * K) := .of_forall hu
    obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (F v)) hu'
    exact tendsto_nhds_limUnder ⟨z,hz⟩
  refine ⟨e, fun v hv => ge_of_tendsto (fixed v hv) (.of_forall (hn v hv)), ?_, ?_⟩
  · intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto ((fixed y hy).div_const y) ((fixed x hx).div_const x)
      (.of_forall fun i => (order i).secant hx hy hxy)
  intro v hv w hw
  have hl := fixed v hv
  have hb := (tendsto_iff_dist_tendsto_zero.mp hw).mul (hl.div_const v)
  rw [zero_mul] at hb
  have hd := hb.add (tendsto_iff_dist_tendsto_zero.mp hl)
  rw [zero_add] at hd
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd)
  filter_upwards [hw.eventually_const_lt hv] with i hi
  exact (dist_triangle _ (F v i) _).trans
    (add_le_add (Arm.variation hs (t i) hv hi) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
