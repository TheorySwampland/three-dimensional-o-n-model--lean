module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Pressure.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Pressure.Width
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Soft
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! The positive field and the resulting hard-pin pressure comparison
hold on the same level filter as the reflected matching. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open NonGaussian MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Screen

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : ℕ → ℕ}

theorem Reflected.small (h : Reflected ν u) (hν : IsFreeBoundaryState betaChi ν) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in level u,
      ∃ w : Site → ℝ, Pressure.Profile ν K R w ∧ ∀ o : ↥(Pressure.volume R),
        ∀ t : ℝ, 0 < t → Positive.cross (Positive.W o)
          (Positive.u R t + Positive.v R t + w) (Positive.v R t) (Positive.u R t) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := h.localEstimate hν
  obtain ⟨A,hA,ha⟩ := Grid.cheap_response hν Current.bounded_twist
  intro ε hε
  obtain ⟨M,hM,hcost⟩ : ∃ M : ℕ, 128 ≤ M ∧ Grid.price C A / M ≤ ε :=
    ((eventually_ge_atTop 128).and
      (((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Grid.price C A)).eventually
        (ge_mem_nhds hε))).exists
  have hm : 0 < M := by omega
  have hg : Tendsto (Grid.width M) (level u) atTop :=
    (Grid.width_grows hM).mono_left (level_le u)
  have hb : Tendsto (fun R => M*Grid.width M R) (level u) atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hm) hg
  refine ⟨Grid.factor M,Grid.factor_pos hm,?_⟩
  filter_upwards [hg.eventually (eventually_gt_atTop 0),(width_level hM).eventually (hc M hM),
    hb.eventually ha] with R hr hread hchoose
  have hs := Grid.width_scale hM hr
  have hu := Grid.width_upper hM hr
  refine ⟨_,Grid.profile hν hs hu,fun o t ht => ?_⟩
  obtain ⟨S,hS,hcheap⟩ := hchoose R hs.large o t ht
  exact (Grid.whole_bound hν hs hM (Nat.mul_div_le _ _) hu hS hA.le hC.le hread o ht
    hcheap).trans hcost

theorem Reflected.pressure (h : Reflected ν u) (hν : IsFreeBoundaryState betaChi ν) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in level u,
      ∃ w : Site → ℝ, Pressure.Profile ν K R w ∧ ∀ o : ↥(Pressure.volume R),
        Pressure.Aligned (Pressure.source o w) (region (Pressure.volume R) (Pressure.inner R))
          (region (Pressure.volume R) (Pressure.seam R)) (1+ε) := by
  intro ε he
  obtain ⟨C,_,hc⟩ := Positive.bound Current.bounded_twist
  let d := Real.log (1+ε) / (Real.pi/2*Real.exp (2*C))
  have hd : 0 < d := div_pos (Real.log_pos (by linarith)) (by positivity)
  have hf : Real.exp (Real.pi/2*(Real.exp (2*C)*d)) = 1+ε := by
    rw [← mul_assoc,show Real.pi/2*Real.exp (2*C)*d = Real.log (1+ε) from
      mul_div_cancel₀ _ (show Real.pi/2*Real.exp (2*C) ≠ 0 by positivity),
      Real.exp_log (by positivity)]
  obtain ⟨K,hK,hk⟩ := h.small hν d hd
  refine ⟨K,hK,?_⟩
  filter_upwards [(level_le u) (eventually_gt_atTop 0),(level_le u) hc,hk] with R hR hC hkr
  obtain ⟨w,hw,hs⟩ := hkr
  refine ⟨w,hw,fun o => Pressure.soft_to_hard (region_disjoint (Pressure.inner_disjoint hR))
    (Pressure.continuous_source o w) ?_⟩
  intro t ht
  have h' := Positive.soft o hR hw.1 ht.le (hC o t ht w hw.1 hw.2.1) hd.le (hs o t ht)
  dsimp only at h'
  rw [hf] at h'
  exact h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
