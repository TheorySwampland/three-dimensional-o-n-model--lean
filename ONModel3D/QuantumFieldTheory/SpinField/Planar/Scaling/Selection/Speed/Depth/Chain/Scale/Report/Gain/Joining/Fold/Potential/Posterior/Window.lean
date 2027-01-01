module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Room

/-! The true local posterior can be tested on the next wider scale with any prescribed exponential precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

namespace Posterior

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)

open Actual.Jet (point)
open Actual.Update.Ring (Step)
open Recovery.Letter (Word)
open WordJet (Direction)
variable (hr : Update.Ring.Physical ν η) (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)


include b hr ht in
theorem window {L : ℕ → ℝ} (hL : Tendsto L l atTop) {B : ℝ} (hB : 0 ≤ B)
    (j k : ℕ) (hk : 0 < k) :
    ∃ r : ℕ, 2 ≤ r ∧ ∃ E ≥ (0:ℝ), ∀ A₀ : ℝ, ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, (((i:ℤ)-R s).natAbs:ℝ) ≤ B*L s →
      ∀ {n N : ℕ}, (n:ℝ) ≤ exp (B*L s) →
      ∀ (hn : n ≤ N) (hs : radius B (L s) ≤ N) {g : Word A n → Direction},
      Envelope (q s i) j r (exp (B*L s)) g →
        Clip (q s (i+1)) j k (exp (E*L s)) (exp (-(A₀*L s))) hs (reverse hκ hq hc Y F s x i hn g) := by
  obtain ⟨r,a,P,h₀,c,hc',h⟩ := clipped b hr ht j k hk
  obtain ⟨C,hC,h⟩ := h 1 one_pos
  refine ⟨r,h₀,fee a B,by unfold fee; positivity,fun A₀ => ?_⟩
  filter_upwards [h,enough hL hB P,hL.eventually_ge_atTop 1,hL.eventually_ge_atTop C,
    hL.eventually_ge_atTop ((1+B+B+A₀)/c)] with s h hu hs hC' hA x hx i hi h₁ n N h₂ hn hN g hg
  obtain ⟨hn',h₃⟩ := hu.2 n h₂
  exact (h x hx i hi hn' hN h₃ (Real.exp_pos _).le hg).mono
    (size_estimate hs hC' hB h₁ h₂ a) (tail_estimate hs hC' h₁ hc' hA hu.1)

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
