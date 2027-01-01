module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Collect

/-! Control a varying test by adding the finitely many contributions to each coefficient. -/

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

open Actual.Jet (Tame Panel curve)
open Actual.Update.Power (Pair extract)
open Actual.Ancestor.Marginal (energySeries energy_zero)
open Actual.Ancestor.Marginal.Grade (path quotient response_expansion convolution)
open Meet.Taylor (table kernel response)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open WordJet (Direction)
open PowerSeries (C coeff)


variable {s r j a P : ℕ} {B : ℝ} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {y : ℕ → Pair A s}

def Envelope (p : Letters A) (d r : ℕ) (D : ℝ) (g : Word A n → Direction) : Prop :=
  ∀ j ≤ d, normAt p r (fun x => coeff j (g x)) ≤ D

theorem envelope {g : Word A n → Direction} (hk : 0 < k) (hb : 0 < B)
    (h : ∀ j ≤ d, Paid p q k r a P δ B (coefficient hc hp y j))
    (hd : 0 ≤ D) (hg : Envelope p d r D g) (hn : n ≤ N) :
    Envelope q d k (((d:ℝ)+1)*(B*(1+n)^a*D)) (projection hc hp y hn g) := by
  intro j hj
  rw [expand]
  refine (norm_sum q hk _ _).trans ?_
  have ht (i : ℕ) (hi : i ∈ range (j+1)) :
      normAt q k (coefficient hc hp y (j-i) n N ⟨hn⟩ (fun x => coeff i (g x))) ≤ B*(1+n)^a*D :=
    ((h _ ((Nat.sub_le _ _).trans hj)).size hn _).trans
      (mul_le_mul_of_nonneg_left (hg i ((mem_range_succ_iff.mp hi).trans hj)) (by positivity))
  refine (sum_le_card_nsmul _ _ _ ht).trans ?_
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hj) le_rfl) (by positivity)

def crop (h : M ≤ N) (g : Word A M → Direction) : Word A N → Direction :=
  g ∘ Recovery.Layer.Band.Tree.extract h

theorem tail {g : Word A n → Direction} (hk : 0 < k) (hb : 0 < B)
    (h : ∀ j ≤ d, Paid p q k r a P δ B (coefficient hc hp y j))
    (hd : 0 ≤ D) (hg : Envelope p d r D g) (hn : n ≤ M) (hs : M ≤ N) (hm : P*(1+n) ≤ M) :
    Envelope q d k (((d:ℝ)+1)*(B*exp (-(δ*M))*D))
      (projection hc hp y (hn.trans hs) g - crop hs (projection hc hp y hn g)) := by
  intro j hj
  have he : (fun x => coeff j
      ((projection hc hp y (hn.trans hs) g - crop hs (projection hc hp y hn g)) x)) =
      ∑ i ∈ range (j+1), restrict A (coefficient hc hp y (j-i)) hn hs (fun x => coeff i (g x)) := by
    change (fun x => coeff j (projection hc hp y (hn.trans hs) g x -
      crop hs (projection hc hp y hn g) x)) = _
    simp only [map_sub]
    change (fun x => coeff j (projection hc hp y (hn.trans hs) g x)) -
      lift hs (fun x => coeff j (projection hc hp y hn g x)) = _
    rw [expand,expand,map_sum,← sum_sub_distrib]
    rfl
  rw [he]
  refine (norm_sum q hk _ _).trans ?_
  have ht (i : ℕ) (hi : i ∈ range (j+1)) :
      normAt q k (restrict A (coefficient hc hp y (j-i)) hn hs
        (fun x => coeff i (g x))) ≤ B*exp (-(δ*M))*D :=
    ((h _ ((Nat.sub_le _ _).trans hj)).tail hn hs hm _).trans
      (mul_le_mul_of_nonneg_left (hg i ((mem_range_succ_iff.mp hi).trans hj)) (by positivity))
  refine (sum_le_card_nsmul _ _ _ ht).trans ?_
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hj) le_rfl) (by positivity)

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
