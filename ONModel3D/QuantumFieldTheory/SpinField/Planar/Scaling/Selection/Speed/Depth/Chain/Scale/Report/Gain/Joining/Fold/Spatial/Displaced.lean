module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Within
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Recurs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Assemble one local coefficient envelope uniformly at either starting index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Jet (Fields Laws Solvers input point)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical Topology
open Update.Ring (Step)
open Recovery.Letter (Word)
open WordJet (Direction)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w₀ : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (hm : 0 < m) (he : Supported ν ε) (hη : η ≤ ε)

set_option maxHeartbeats 900000 in
include b hr ht hm he hη in
theorem shifted_envelopes (k r L : ℕ) (h₁ : 2 ≤ r) (h₂ : 0 < L) :
    ∃ J a P : ℕ, 2 ≤ J ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {z t M n : ℕ} (hn : n ≤ M), z ≤ 1 → z+t ≤ R s → t ≤ M →
      P*(1+n) ≤ M → ∀ {G : ℕ → Word A M → Direction} {g₀ : Word A n → Direction}
      {H : ℝ}, 0 ≤ H → G 0 = crop hn g₀ →
      BoundedJet (table (q s (R s+z)) (positive (hq s (R s+z)) hκ) (box M)) k J H (G 0) →
      Evolves hc hκ hq Y F s x (R s+z) t G →
      ∀ i ≤ t, ∃ g : Word A (M/L) → Direction,
        Word.Fold.Potential.Posterior.Envelope (q s (R s+z+i)) k (2*r) (C*(1+M)^a*H*exp (γ*t)) g ∧
        Word.Fold.Potential.Posterior.Envelope (q s (R s+z+i)) k r (C*(1+M)^a*H*exp (γ*t-c*M))
          (G i - crop (Nat.div_le_self M L) g) := by

  obtain ⟨J,a,P,hJ,c,hc',h⟩ :=
    (within b hr ht hm he hη).localized (k+1) r L h₁ h₂
  refine ⟨J,a,P,hJ,c,hc',fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ

  refine ⟨C*exp γ,one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp_iff.mpr hγ.le),?_⟩
  filter_upwards [all_spans h] with s h x hx z t M n hn hz ht₀ ht' hP G g₀ H hH h₀ hg hG i hi
  have hh' := @h (z+t) x hx (z+t+z) t M n hn
    (by rw [span_pair ht₀]; omega) ht' hP (parts G) H hH
  simp only [sample_pair,span_pair ht₀,offset_add ht₀,offset_pair ht₀] at hh'
  have hs := hh'
    (starts_jet (positive (hq s (R s+z)) hκ) (by omega) h₀ hg) hG.recurs
  obtain ⟨g,hu,hv⟩ := assemble hs hi
  have hp := offset_bill hC hH hγ hz t a M
  refine ⟨g,hu.mono le_rfl le_rfl hp,hv.mono le_rfl le_rfl ?_⟩
  rw [sub_eq_add_neg,Real.exp_add]
  exact (mul_le_mul_of_nonneg_left hp (Real.exp_pos (-(c*M))).le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
