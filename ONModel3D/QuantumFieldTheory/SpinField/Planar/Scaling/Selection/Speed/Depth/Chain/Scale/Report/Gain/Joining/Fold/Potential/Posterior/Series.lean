module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Node
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series

/-! For the true moving series the size and radius of the input suffice to price both reverse steps. -/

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


def reverse (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (hc : Meet.Mixing.Interior K)
    (Y : Fields X q) (F : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ) {n N : ℕ} (hn : n ≤ N) (g : Word A n → Direction) :=
  projection hc (positive (hq s i) hκ) (point hκ (hq s) (Y s x) (F s x) i) hn g

include b hr ht in
theorem series (j k : ℕ) (hk : 0 < k) :
    ∃ r a P : ℕ, 2 ≤ r ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, ∀ {n N : ℕ} (hn : n ≤ N)
      {g : Word A n → Direction} {D : ℝ}, 0 ≤ D → Envelope (q s i) j r D g →
        Envelope (q s (i+1)) j k (C*discount γ (i-R s)*(1+n)^a*D)
          (reverse hκ hq hc Y F s x i hn g) ∧
        ∀ {M : ℕ} (hm : n ≤ M) (hs : M ≤ N), P*(1+n) ≤ M →
          Envelope (q s (i+1)) j k (C*discount γ (i-R s)*exp (-(c*M))*D)
            (reverse hκ hq hc Y F s x i hn g - crop hs (reverse hκ hq hc Y F s x i hm g)) := by
  have hu := collect (fun d => node hr ht (fun s i => positive (hq s i) hκ)
    (fun s i => positive (hq s (i+1)) hκ) hk d (Z := input hκ hq Y F)
    (fun t _ => (b.stage t).tame b.built)) j
  obtain ⟨r,a,P,h₀,c,hc',h⟩ := hu
  refine ⟨r,a,P,h₀,c,hc',fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  refine ⟨((j:ℝ)+1)*C,by positivity,?_⟩
  filter_upwards [h] with s he x hx i hi n N hn g D hD hg
  have hp := he x hx i hi
  constructor
  · simpa only [mul_assoc] using! envelope hk (mul_pos hC (discount_pos _ _)) hp hD hg hn
  intro M hm hs hM
  simpa only [mul_assoc] using! tail hk (mul_pos hC (discount_pos _ _)) hp hD hg hm hs hM

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
