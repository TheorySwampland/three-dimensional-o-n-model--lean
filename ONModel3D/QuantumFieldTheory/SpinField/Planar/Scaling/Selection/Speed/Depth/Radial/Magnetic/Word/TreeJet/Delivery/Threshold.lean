module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Link.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Aperture
import Mathlib.Tactic.Positivity

/-! Use the exact tolerance reserved for the free wall together with the tolerance of the physical leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Critical MeasureTheory NonGaussian Filter Real Finset
open Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (iterate)
open Recovery.Layer.Band (domain)
open Meet.Terminal (rule)
open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Layout (Placed depth origin reach)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Entry

theorem shared (hν : IsFreeBoundaryState betaChi ν) {ε : ℝ}
    (hε : ε ≤ (Transfer.ring hν).choose) :
    ∃ k n₀ : ℕ, 0 < k ∧ ∀ N ≥ k, ∀ᶠ j : ℕ in atTop, Resolved ν j N n₀ ε := by
  obtain ⟨k,n₀,hk,he⟩ := (Transfer.ring hν).choose_spec.2
  refine ⟨k,n₀,hk,fun N hN => ?_⟩
  filter_upwards [he,eventually_ge_atTop 4] with
    j hj h₀ A _ _ _ _ m L K hc P Q hr hm hs d n p y h ha hn I _ V hv b hb f hf
  let H := Layout.reach m (j^N) d
  have hH : j^k ≤ H :=
    (Nat.pow_le_pow_right (by omega : 0 < j) (by omega : k ≤ 4*N)).trans
      (h.gap.trans (Nat.sub_le _ _))
  have h₁ : 4 ≤ H := h₀.trans ((le_self_pow₀ (by omega) hk.ne').trans hH)
  have hi := prediction_interior P hc hr (h.within hc) hv Q hm hν h.room ha hf
  have hs' := hs _ h.stop_le H h₁
  have he := (hj _ _ _ hH (fun v hv => (hs' v hv).trans hε) (hn.trans hb) hb _ hi).2
  unfold bias Kernel.recentered
  simp_rw [report_placed P hc hr (h.within hc) y]
  exact he

end Entry

theorem square_late (c : ℝ) :
    ∀ᶠ j : ℕ in atTop, exp (-((j:ℝ)^2)) ≤ exp (-c*j) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop c] with j hj
  rw [exp_le_exp,neg_mul,neg_le_neg_iff,sq]
  exact mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
