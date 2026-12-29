module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Place a disk in a narrow column at a much larger length scale.
The empty prior is bare everywhere. Purity is used in the finite
box, before taking either of the two physical limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Metric Filter MeasureTheory StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Plane (entropy layer record)
open NonGaussian (betaChi)
open Arm.Opening.Guard (thin_of_germ germ dense corner island readings)
open Window.Pulse.Tube.Box (outside_eq)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

theorem remote (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε) :
    ∃ m : ℝ, 1 < m ∧ ∀ᶠ r : ℝ in atTop,
      exteriorCost (entropy ν) (ball 0 r) (ball 0 (m*r)) ≤ ε := by
  have hsl := Arm.Opening.Guard.slit hν (dense hν)
  have hh := Opening.section_bound hν (thin_of_germ hν (germ hν)) hsl (corner hν) one_pos
  have hi := island hν hsl Prior.Sheet.moment Prior.small_bound
  have hn := Opening.narrow hν readings hi hh (by norm_num : (0:ℝ) < 1/2) hε
  obtain ⟨e,he,h₀⟩ := (hn.and (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).exists
  let m := 2/e
  have hm : 2 ≤ m := (le_div_iff₀ h₀.1).mpr (by linarith only [h₀.2])
  have hp : 1 < m := by linarith only [hm]
  have hM : 0 < m := zero_lt_one.trans hp
  have ht : Tendsto (fun r : ℝ => m*r) atTop atTop := tendsto_id.const_mul_atTop hM
  refine ⟨m,hp,?_⟩
  filter_upwards [ht.eventually he,eventually_gt_atTop (0:ℝ)] with r hr hr'
  have hR := mul_le_mul_of_nonneg_right hm hr'.le
  have hw : Sweep.Window (∅ : Set ℂ) := ⟨MeasurableSet.empty,Bornology.isBounded_empty⟩
  have hf : (∅ : Set ℂ) ∈ Opening.family 1 (m*r) e :=
    fun _ _ => ⟨∅,by simp,fun _ _ => .inl fun _ h => h.elim⟩
  have hz := hr ∅ hf hw
  have hA := window_ball (0:ℂ) r
  have hB := window_ball (0:ℂ) (m*r)
  have hAB : ball (0:ℂ) r ⊆ ball 0 (m*r) := ball_subset_ball (by linarith only [hR,hr'])
  have hW : ball (0:ℂ) r ⊆ Arm.Slot.seam (m*r) e := by
    intro z h
    have hx := mem_ball.mp h
    rw [dist_zero_right] at hx
    have he' : e*(m*r) = 2*r := by rw [← mul_assoc,show e*m = 2 from mul_div_cancel₀ 2 h₀.1.ne']
    rw [Arm.Slot.mem_seam,Arm.Opening.disk,← abs_lt,he']
    exact ⟨by linarith only [hR,hx,hr'],(Complex.abs_re_le_norm z).trans_lt
      (by linarith only [hx,hr'])⟩
  have h₁ := integrable_sites (entropy ν) hA
  have h₂ := integrable_sites (entropy ν) hB
  have h₃ := integrable_sites (entropy ν) (hB.sdiff hA)
  unfold exteriorCost Sweep.average
  rw [← integral_add' h₁ h₂,← integral_sub' (h₁.add h₂) h₃]
  refine (integral_mono_ae ((h₁.add h₂).sub h₃) (integrable_const ε) ?_).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])
  filter_upwards [hz] with ω hω
  have he' : sites ω ∅ = ∅ := by ext; simp [mem_sites hw.bounded]
  have h := Plane.box hν
  let A := sites ω (ball 0 r)
  let B := sites ω (ball 0 (m*r))
  have hab : A ⊆ B := sites_mono hB.bounded hAB ω
  simp only [Pi.sub_apply,Pi.add_apply,sites_sdiff hB.bounded hA.bounded]
  apply le_of_tendsto (((h.read A).add (h.read B)).sub (h.read (B \ A)))
  filter_upwards [hω,h.finite,h.grow.eventually_ge_atTop B] with n hn' hl hk
  rw [← outside_eq hl hab hk]
  rw [he',Finset.sdiff_empty] at hn'
  refine hn' _ _ (sites_mono (Arm.Slot.window_seam ..).bounded hW ω)
    (hab.trans hk) Finset.sdiff_subset ?_
  intro i hi j hj
  have ha := mem_ball.mp ((mem_sites hA.bounded).mp hi)
  have hb : m*r ≤ dist (position ω j) 0 := le_of_not_gt fun h =>
    (Finset.mem_sdiff.mp hj).2 ((mem_sites hB.bounded).mpr (mem_ball.mpr h))
  rw [dist_zero_right] at ha hb
  rw [norm_sub_rev]
  exact le_trans (by linarith only [ha,hb,hR])
    (norm_sub_norm_le (position ω j) (position ω i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
