module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Operation

/-! An arbitrary tame background gives a controlled posterior at each homogeneous order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000

open Meet.Green (discount discount_pos)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {R : ℕ → ℕ}
    {u v : ℕ → ℕ → Letters A} {U W : ℕ → X → ℕ → Rule A}


open Actual.Jet (Tame Panel discount_power)
open Actual.Update.Ring (input_le input_two)
open Meet.Green (discount_one)

def rule (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (H : Layers A) (d : ℕ) : Rule A :=
  fun _ N h f => posterior hc hp N d H (lift h.down f)

variable [Nonempty A] {S : ℕ → ℕ} {Z : Panel A X S}
    {hc : Meet.Mixing.Interior K}

theorem operation (h : Tame l R u v Z)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (u s i) (v s i) η)
    (hp : ∀ s i S x, 0 < entries (u s i) S x) (hq : ∀ s i S x, 0 < entries (v s i) S x)
    (hk : 0 < k) (d : ℕ) :
    Uniform l R u v k (fun s x i => rule hc (hp s i) (Z s x i).1 d) := by
  have hi := (input_two d hk).trans (input_le _ _)
  obtain ⟨_,_,_,h⟩ := h
  obtain ⟨δ,hδ,h⟩ := h _ hi
  obtain ⟨c,hc',C,hC,M,hb⟩ := estimate hr m d k hk hδ
  refine ⟨input d k,3*d,max M (span d),hi,c,hc',fun γ hγ => ?_⟩
  let t := γ/((d+1:ℕ):ℝ)
  have ht₀ : 0 < t := by unfold t; positivity
  obtain ⟨B,hB,h⟩ := h t ht₀
  refine ⟨B^d*C,by positivity,?_⟩
  filter_upwards [h,ht] with s h ht x hx i hi
  let D := B * discount t ((i:ℤ)-R s)
  have hD : 0 < D := mul_pos hB (discount_pos ..)
  have hf {n N : ℕ} (hn : n ≤ N) := hb hc (hp s i) (hq s i) (ht i hi) hD (h x hx i hi).field hn
  have he : D^d*C ≤ B^d*C*discount γ (i-R s) := by
    rw [mul_right_comm (B^d) C,show D = B * discount t ((i:ℤ)-R s) from rfl,mul_pow]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_pos hB _).le) hC.le
    exact (pow_le_pow_right₀ (discount_one ht₀.le _) (Nat.le_succ d)).trans_eq
      (discount_power (Nat.succ_pos d) γ _)
  constructor
  · intro n N hn f
    refine (hf hn f).1.trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity))
      (Reverse.normAt_nonneg ..)
  intro n j N hn hs hm f
  rw [Nat.mul_add,Nat.mul_one] at hm
  have hj : M ≤ j := (le_max_left _ _).trans ((Nat.le_add_right ..).trans hm)
  have hj' : span d*n ≤ j := (Nat.mul_le_mul_right _ (le_max_right ..)).trans
    ((Nat.le_add_left ..).trans hm)
  refine ((hf (hn.trans hs) f).2 hj hs hj' hn).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    (Reverse.normAt_nonneg ..)

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
