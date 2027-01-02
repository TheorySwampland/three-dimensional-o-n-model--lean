module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Link.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Obtain the free-cube residual on every placed ring in the actual relay domain, including polynomial starting radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (iterate)
open Meet.Terminal (rule)
open Real (exp)
open TreeJet (Kernel Model Measured Residual bias)
open Relay.Layout (Placed Plan wall)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m N j B n i L n₀ : ℕ} {p : Site}
    {R ρ τ b r : Spacing} {δ η : ℝ}
    {A I : Type} [Fintype A] [Fintype I] {K : Channel (width m) A}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}

attribute [local instance] Panel.finite

def Resolution (ν : ProbabilityMeasure Ω) (j N n₀ : ℕ) (δ : ℝ) :=
  ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (P : Sensor A 0 L) (Q : Model (↥(Layout.domain m j) → A)),
    Repeated L P.read → Measured P ν Q → Restore.Passive hc P j δ →
    ∀ {d n : ℕ} {p : Site} (h : Placed m N j d p),
      3*(width L*d) ≤ 4*n → n₀ ≤ n →
      ∀ {I : Type} [Fintype I] {V : Kernel (↥(Layout.domain m j) → A) I},
        V.Uses ↑(TreeJet.Layout.inner m (j^N) d p) →
        Residual Q (h.sample hc) V P (center 0 L p) n (exp (-((j:ℝ)^2)))

theorem resolution (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∃ k n₀ : ℕ, 0 < k ∧ ∀ N ≥ k, ∀ᶠ j : ℕ in atTop, Resolution ν j N n₀ δ := by
  obtain ⟨δ,hδ,k,n₀,hk,he⟩ := TreeJet.Transfer.ring hν
  refine ⟨δ,hδ,k,n₀,hk,fun N hN => ?_⟩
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
