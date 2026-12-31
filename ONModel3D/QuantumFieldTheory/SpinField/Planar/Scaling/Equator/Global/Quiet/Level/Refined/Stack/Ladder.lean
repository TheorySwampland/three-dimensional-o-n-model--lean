module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Select
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The integrated cost of one moving layer is its delay times the aggregate price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (chain flip)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H}
open MeasureTheory Filter
open Latitude (widths)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Pencil (base top fee clip)

variable {G : Ground H} {a b d r B : ℝ}
    {f : ℝ → ℝ≥0∞}

def Local (s : ℝ) := {r ∈ widths | |r-s| ≤ 1/500}

def Ladder (G : Ground H) (x : H) (a d : ℝ) (f : ℝ → ℝ≥0∞) :=
  ∀ s ∈ widths, ∃ (D E W : VonNeumannAlgebra H) (L R : ℝ → VonNeumannAlgebra H),
    Approximable W ∧ Apart E W ∧ chargeAt x D E W ≤ fee G x a s ∧
    Ordered D E (Local s) d L R ∧ (∀ r ∈ Local s, f r ≤ chargeAt x (L r) (R r) W)

def Bound (B : ℝ) (f : ℝ → ℝ≥0∞) :=
  ∃ g : ℝ → ℝ, IntegrableOn g widths ∧ (∫ r in widths, g r) ≤ B ∧
    ∀ᵐ r : ℝ ∂volume.restrict widths, 0 ≤ g r ∧ f r ≤ ENNReal.ofReal (g r)

theorem Ladder.bound (h : Ladder G x a d f) (v : Vacuum x)
    (hp : Pencil.Priced G x a B) (hd : 0 ≤ d) (hb : 0 < B) :
    Bound (8000000*d*B) f := by
  have hk := (show 0 ≤ 2000*B by positivity)
  have hi (b : ℝ) (hu : b ∈ Icc (49/100:ℝ) (52/100)) :
      ∃ g : ℝ → ℝ, Monotone g ∧ (∀ r, g r ∈ Icc (0:ℝ) (2000*B)) ∧
      ∀ r ∈ Icc b (b+1/1000), r ∈ widths →
        f r ≤ ENNReal.ofReal (g (r+d)-g r) := by
    obtain ⟨s,hs,h₁,h₂⟩ := choose_pencil hp hb hu
    obtain ⟨D,E,W,L,R,hw,he,hc,ho,hh⟩ := h s hs
    obtain ⟨g,hg,hk',ht⟩ := ho.envelope v hw he hk (hc.trans h₂)
    refine ⟨g,hg,hk',fun r hr hR => ?_⟩
    have hx : r ∈ Local s :=
      ⟨hR,abs_le.mpr ⟨by linarith only [hr.1,(abs_le.mp h₁).2],
        by linarith only [hr.2,(abs_le.mp h₁).1]⟩⟩
    exact (hh r hx).trans (ht r hx)
  have ho : Slice.Paid (1/1000) 0 d (2000*B) (fun r => (f r).toReal) := by
    intro b hu
    obtain ⟨g,hg,hg',he⟩ := hi b hu
    refine ⟨g,hg,hg',.of_forall fun r hr hR => ?_⟩
    rw [abs_of_nonneg ENNReal.toReal_nonneg,zero_add]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he r hr hR)).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr (hg (le_add_of_nonneg_right hd))))
  obtain ⟨g,hg,h₁,h₂⟩ := ho.bounds (by norm_num) (by norm_num) le_rfl hd hk
  refine ⟨g,hg,h₁.trans_eq (by ring),?_⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet widths from measurableSet_Ioo),
    h₂] with r hr he
  obtain ⟨_,_,_,hh⟩ := hi r (Ioo_subset_Icc_self hr)
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hh r ⟨le_rfl,by linarith⟩ hr)
  rw [abs_of_nonneg ENNReal.toReal_nonneg] at he
  exact ⟨ENNReal.toReal_nonneg.trans he,(ENNReal.ofReal_toReal hf).symm.le.trans
    (ENNReal.ofReal_le_ofReal he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
