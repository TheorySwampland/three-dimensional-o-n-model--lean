module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Resolution
import Mathlib.Tactic.Positivity

/-! Use the original ring tolerance for every residual on the relay domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Fixed

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Real (exp)
open TreeJet (Kernel bias)
open Relay.Layout (Placed)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

attribute [local instance] Panel.finite

theorem resolution (hν : IsFreeBoundaryState betaChi ν) :
    ∃ k n₀ : ℕ, 0 < k ∧ ∀ N ≥ k, ∀ᶠ j : ℕ in atTop,
      Relative.Resolution ν j N n₀ (TreeJet.Transfer.ring hν).choose := by
  obtain ⟨k,n₀,hk,he⟩ := (TreeJet.Transfer.ring hν).choose_spec.2
  refine ⟨k,n₀,hk,fun N hN => ?_⟩
  filter_upwards [he,eventually_ge_atTop 4] with
    j hj h₀ A _ _ _ _ m L K hc P Q hr hm hs d n p h ha hn I _ V hv w hw f hf
  let H := TreeJet.Layout.reach m (j^N) d
  have hH : j^k ≤ H :=
    (Nat.pow_le_pow_right (by omega : 0 < j) (by omega : k ≤ 4*N)).trans
      (h.gap.trans (Nat.sub_le _ _))
  have h₁ : 4 ≤ H := h₀.trans ((le_self_pow₀ (by omega) hk.ne').trans hH)
  have ha' : TreeJet.Layout.Aligned L d n p (center 0 L p) :=
    ⟨by rw [dist_self]; positivity,ha⟩
  have hi := TreeJet.Entry.prediction_interior P hc hr (h.sensor hc).within hv Q hm hν h.room ha' hf
  have he := (hj _ _ _ hH (hs _ h.length H h₁) (hn.trans hw) hw _ hi).2
  unfold bias Kernel.recentered
  have hz := TreeJet.Entry.report_placed P hc hr (h.sensor hc).within (center 0 L p)
  simp_rw [Layout.Placed.sample,hz]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Fixed
end
