module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Definition
public import UniqueCFT.Entropy.Loop.Corner.RightAngle
import Mathlib.Tactic.Linarith

/-! # One common comparison at both flat ends of a strip

The comparison strip has the largest allowed extension past the flat part.
After translating an end to the origin, it contains the original strip.
The opposite end uses reflection in the horizontal axis as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.End

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner TwoSided Inner.Polygon

variable {S : Finset Sweep.Site → ℝ} {b R c y : ℝ} {f : ℝ → ℝ}

/-- The largest relative displacement after a flat margin of length `R`. -/
def step (R y : ℝ) : ℝ := if y < R then 0 else 5*R/4

theorem measurable_step (R : ℝ) : Measurable (step R) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

def read (S : Finset Sweep.Site → ℝ) (R y : ℝ) : ℝ :=
  rootCost S (Shoulder.Corner.front (4*R) (step R)) (Complex.mk 0 (-y))

def fee (S : Finset Sweep.Site → ℝ) (R : ℝ) : ℝ :=
  ∫ y in Ioo 0 (R/2), read S R y

theorem integrable_read (hb : SiteBound S b) (R u v : ℝ) :
    IntegrableOn (read S R) (Ioo u v) := by
  have hm : Measurable (read S R) := by
    apply measurable_rootCost S (K := fun _ => Shoulder.Corner.front (4*R) (step R))
      (measurable_snd (measurable_front _ (measurable_step R)))
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_const.prodMk measurable_id'.neg)
  exact Integrable.of_bound hm.aestronglyMeasurable b
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact rootCost_bound hb _ _)

theorem read_le (hs : StripEntropy S b) (hf : Measurable f)
    (hb : ∀ y ∈ Ioo 0 (4*R), |f y| ≤ 5*R/8)
    (hl : ∀ y ∈ Ioo 0 R, f y = c) (hy : y ∈ Ioo 0 R) :
    read S R y ≤ rootCost S (Shoulder.Corner.front (4*R) f) (Complex.mk (-f y) (-y)) := by
  let g := fun x => f x - c
  have hi : Shoulder.Corner.front (4*R) g ⊆ Shoulder.Corner.front (4*R) (step R) := by
    rintro z ⟨hz,hx⟩
    refine ⟨hz, lt_of_le_of_lt (neg_le_neg ?_) hx⟩
    dsimp only [step,g]
    split_ifs with h
    · rw [hl _ ⟨hz.1,h⟩,sub_self]
    have hc := (abs_le.mp (hb y ⟨hy.1, by linarith only [hy.1,hy.2]⟩)).1
    linarith only [hc,hl y hy,(abs_le.mp (hb _ hz)).2]
  have ht (w : ℂ) : w + Complex.mk (-c) 0 ∈ Shoulder.Corner.front (4*R) f ↔ w ∈ Shoulder.Corner.front (4*R) g := by
    simp only [Shoulder.Corner.front,mem_ofPred_eq,g,Complex.add_im,Complex.add_re,add_zero]
    apply and_congr_right
    intro _
    constructor <;> intro h <;> linarith only [h]
  have he := inside_translate S _ ht (Complex.mk 0 (-y))
  rw [show Complex.mk 0 (-y) + Complex.mk (-c) 0 = Complex.mk (-f y) (-y) by
    apply Complex.ext <;> simp [hl y hy]] at he
  exact (rootCost_antitone hs.submod hs.site (measurable_front _ (hf.sub measurable_const))
    (measurable_front _ (measurable_step R)) hi _).trans_eq he.symm

theorem reflect (hφ : Inner.FlipInvariant S) (f : ℝ → ℝ) (R y : ℝ) :
    rootCost S (Shoulder.Corner.front (4*R) (fun x => f (4*R - x))) (Complex.mk (-f (4*R-y)) (-y)) =
      rootCost S (Shoulder.Corner.front (4*R) f) (Complex.mk (-f (4*R-y)) (-(4*R-y))) := by
  let d := Complex.mk 0 (-(4*R))
  let A := (fun w => w+d) ⁻¹' Shoulder.Corner.front (4*R) f
  have he (w : ℂ) : ((1:Circle) : ℂ) * conj w ∈ A ↔
      w ∈ Shoulder.Corner.front (4*R) (fun x => f (4*R - x)) := by
    simp only [A,mem_preimage,d,Circle.coe_one,one_mul,Shoulder.Corner.front,mem_ofPred_eq,Complex.add_im,
      Complex.add_re,Complex.conj_im,Complex.conj_re,add_zero,mem_Ioo,
      show -(-w.im + -(4*R)) = 4*R - -w.im by linarith]
    apply and_congr_left
    intro _
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  let z := Complex.mk (-f (4*R-y)) (-y)
  have hr := rootCost_reflect hφ 1 he z
  have ht := inside_translate (A := A) (B := Shoulder.Corner.front (4*R) f) S d (fun _ => Iff.rfl)
    (((1:Circle) : ℂ) * conj z)
  rw [show ((1:Circle) : ℂ) * conj z + d = Complex.mk (-f (4*R-y)) (-(4*R-y)) by
    apply Complex.ext <;> simp [d,z]
    linarith] at ht
  exact (ht.trans hr).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.End
end
