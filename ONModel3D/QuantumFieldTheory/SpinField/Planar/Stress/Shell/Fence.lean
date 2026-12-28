module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Spin

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Fence.Graph

/-!
# Comparison with the detached cross

A single fixed-ratio pinning bound controls the cost of removing all
remaining attachments at the tips. The signed test on the inner
section can depend on all its sites jointly.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Fence

open Joint

open Critical NonGaussian Construction Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {Ω A B S T : Finset Site} {D E : Finset LatticeBond}
    {β C : ℝ} {o : ↥Ω}

theorem Extension.estimate {P : Finset Site} {d : ℝ}
    (h : Extension Ω B T D) (o : ↥Ω)
    (hA : A ⊆ B \ T) (hs : S ⊆ B \ T) (hd : Disjoint A S)
    (ha : neighborhood A ∩ B ⊆ A ∪ S)
    (hC : 0 < C) (hc : Cost betaChi B S T C)
    {X Y : Observable} (hf : Continuous X) (hx : DependsOn X (A : Set Site))
    (hy : Continuous Y) (hu : DependsOn Y (P : Set Site))
    (hb : ∀ σ, |Y σ| ≤ 1) (hp : P ⊆ Ω) (ho : Disjoint P A)
    (ht : ∀ Z : Observable, Continuous Z → DependsOn Z (S : Set Site) → (∀ σ, |Z σ| ≤ 1) →
      (∫ σ, X σ * Z σ ∂(volumeLaw betaChi B 0 (exterior 0)).toMeasure) ≤ d) :
    |Delete.read o D (fun σ => X σ * Y σ)| ≤ C * d := by
  have hm := marginal_upper (h.separates o NonGaussian.Threshold.betaChi_pos.le hs) hC
    (hc.pinBound o h.volume)
  have hB : A ⊆ B := hA.trans Finset.sdiff_subset
  have hS : S ⊆ B := hs.trans Finset.sdiff_subset
  have hAway := (show Reads (sample Ω Y) (region Ω P) from sample_depends hp hu).away
    (region_disjoint ho)
  have he : Delete.read o D (fun σ => X σ * Y σ) =
      average (Tube.weight betaChi o D) (fun z => sample Ω Y z * sample Ω X z) := by
    unfold Delete.read
    congr 1
    exact funext fun z => mul_comm _ _
  rw [he]
  refine bound (h.agrees o hA hd ha) hC.le (continuous_sample hy) hAway
    (fun _ => hb _) (continuous_sample hf) (sample_depends (hB.trans h.volume) hx) hm ?_
  intro U hU hr h₀
  have hZ := observe_reads hr
  have hcont := observe_continuous hU
  have hloc : DependsOn (fun σ => X σ * observeAngles Ω U σ) (B : Set Site) :=
    fun ⦃_ _⦄ hsw => congrArg₂ (· * ·) (hx fun _ hi => hsw _ (hB hi))
      (hZ fun _ hi => hsw _ (hS hi))
  have hw := ht _ hcont hZ (fun _ => h₀ _)
  rw [← average_induced betaChi o h.volume (hf.fun_mul hcont) hloc] at hw
  have hh : sample Ω (fun σ => X σ * observeAngles Ω U σ) =
      fun z => U z * sample Ω X z := by
    funext z
    change sample Ω X z * sample Ω (observeAngles Ω U) z = _
    rw [sample_observe, mul_comm]
  rw [hh] at hw
  exact hw

end Fence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
