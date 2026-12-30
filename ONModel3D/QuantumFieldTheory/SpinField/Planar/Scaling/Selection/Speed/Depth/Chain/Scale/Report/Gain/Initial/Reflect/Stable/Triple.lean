module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair.Cost
import Mathlib.Tactic.Linarith

/-! One stationary ring or three separated stationary tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open Finset Reference Carrier MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [MeasurableSpace A]
    {f g j a : (Site → A) → ℝ} {r l n s t m : ℕ} {x y z : Site}
    {p q : Letters A} {d c J U V : ℝ}

theorem Separated.ring (h : Separated p d c J) (hf : Reads (box r) f)
    (hg : Reads (box n \ box t) g) (hr : (r:ℝ)+1 ≤ d^c*t) :
    expect p (f*g) ≤ 2*expect p f*expect p g + d^J :=
  h.center hf hg Finset.disjoint_sdiff.symm hr

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

theorem Reads.expect_le_one {W : Finset Site} (h : Reads W f) (p : Letters A) :
    expect p f ≤ 1 := (integral_mono (Spin.word_integrable h.support _) (integrable_const 1)
      h.unit).trans_eq (by simp)

theorem Reads.expect_le {W Z : Finset Site} (hf : Reads W f) (hg : Reads Z g) (p : Letters A)
    (hle : ∀ w, f w ≤ g w) : expect p f ≤ expect p g :=
  integral_mono (Spin.word_integrable hf.support _) (Spin.word_integrable hg.support _) hle

/-- Charge the two earlier endpoint tests separately against the
remote third test. The error is independent of their probabilities. -/
theorem Separated.triple (h : Separated p d c J) {W : Finset Site}
    (hf : Reads W f) (hg : Reads (moveBox x (box r)) g) (hj : Reads (moveBox y (box r)) j)
    (ha : Reads (moveBox z (box m)) a) (hfj : ∀ w, f w ≤ g w*j w)
    (hr : r < s) (hm : m ≤ t) (hv : (r:ℝ)+1 ≤ d^c*s)
    (hd : 4*((s:ℝ)+s) < dist x y) (hx : 4*((s:ℝ)+t) < dist x z)
    (hy : 4*((s:ℝ)+t) < dist y z)
    (h₁ : expect p g ≤ U) (h₂ : expect p j ≤ U) (h₃ : expect p a ≤ V) :
    expect p (f*a) ≤ 4*(U^2*V) + 3*d^J := by
  have hdis (u : Site) (hu : 4*((s:ℝ)+t) < dist u z) :
      Disjoint (moveBox z (box m)) (moveBox u (box s)) :=
    (distant_sites hu).symm.mono_left (map_subset_map.mpr (Critical.Cut.box_subset hm))
  have hd' : Disjoint (moveBox y (box r)) (moveBox x (box s)) :=
    (distant_sites hd).symm.mono_left (map_subset_map.mpr (Critical.Cut.box_subset hr.le))
  have he := h.test hg (hj.mul ha) (disjoint_union_left.mpr ⟨hd',hdis _ hx⟩) hv
  have he' := h.test hj ha (hdis _ hy) hv

  have hg₀ := hg.expect_nonneg p
  have hj₀ := hj.expect_nonneg p
  have hmain : (expect p g*expect p j)*expect p a ≤ U^2*V := by
    rw [pow_two]
    exact mul_le_mul (mul_le_mul h₁ h₂ hj₀ (hg₀.trans h₁)) h₃ (ha.expect_nonneg p)
      (mul_self_nonneg _)
  have herr := mul_le_mul_of_nonneg_right (hg.expect_le_one p) (Real.rpow_nonneg h.pos.le J)
  have hpair := mul_le_mul_of_nonneg_left he' (mul_nonneg zero_le_two hg₀)
  refine ((hf.mul ha).expect_le (hg.mul (hj.mul ha)) p (fun w => ?_)).trans (he.trans ?_)
  · exact (mul_le_mul_of_nonneg_right (hfj w) (ha.pos w)).trans_eq (mul_assoc _ _ _)
  · linarith only [hmain,herr,hpair]

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
