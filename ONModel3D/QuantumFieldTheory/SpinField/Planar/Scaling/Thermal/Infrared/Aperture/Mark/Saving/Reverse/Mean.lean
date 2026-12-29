module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Pair

/-! Average each partner class separately. The two unmarked root
factors consume the endpoint normalization. A single mark retains
a two-point function on its own two unused labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse

open NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Current.Twist.Row.Aperture.Saving (Cell ends band forward ball)
open Current.Twist.Row.Aperture.Saving renaming pair → pairLabel, read → tableRead
open Current.Twist.Row.Aperture.Saving.Reverse
open scoped ENNReal

variable {β : Length.Band}

variable {N j r : ℕ} {x y u v : Cell N} {L t S C : ℝ}
variable {V : Contact.Annulus} {E D : ℝ}

section
variable (β : Length.Band)

def zeroTerm (x y : Cell N) : ReadingPair N := fun U W =>
  tableRead (Clock.graph β N) 1 (pairLabel (x,x)) (pairLabel U) *
    tableRead (Clock.graph β N) 1 (pairLabel (y,y)) (pairLabel W)

def oneTerm (x y : Cell N) (L t S : ℝ) (i k : Bool) : ReadingPair N := fun U W =>
  loose (Clock.graph β N) U W i k * ∑ a ∈ band x.val t S,
    forward (Clock.graph β N) (ball x.val L) x y (a,a) (get U i,get W k)

def twoTerm (x y : Cell N) (L t S : ℝ) : ReadingPair N := fun U W =>
  tableRead (Clock.graph β N) 1 (pairLabel U) (pairLabel W) * ∑ a ∈ band x.val t S, ∑ b ∈ partners x.val t S a,
    forward (Clock.graph β N) (ball x.val L) x y (a,a) (b,b)

def firstTest (N r : ℕ) (i k : Bool) : ReadingPair N := fun U W =>
  loose (Clock.graph β N) U W i k * ENNReal.ofReal (axial (XY.freeState β) r + twoPoint (XY.freeState β) ((get U i).val - (get W k).val))

def lastTest (N : ℕ) : ReadingPair N := fun U W => tableRead (Clock.graph β N) 1 (pairLabel U) (pairLabel W)

end

theorem zero_mean (hm : 20 ≤ V.a * 2^V.L) (hj : V.L ≤ j) (hD : 0 < D)
    (h : PairBound β j V.L D) (x y : Cell N) :
    Average β V j x.val y.val (zeroTerm β x y) (D^2 * amplitude (XY.freeState β) (2^j)^2) := by
  have hg := (Length.Return.Active.band β).axial_pos (2^j)
  have hb := (Length.Return.Active.band β).amplitude_pos (2^j)
  have he {z : Cell N} {U : Cell N × Cell N} (hU : U ∈ ends V N j z.val) :
      tableRead (Clock.graph β N) 1 (pairLabel (z,z)) (pairLabel U) ≤ ENNReal.ofReal (D * amplitude (XY.freeState β) (2^j) * axial (XY.freeState β) (2^j)) := by
    have h₁ := Current.Twist.Row.Aperture.Saving.Forward.rim_gap hm hj (Finset.mem_product.mp hU).1
    have h₂ := Current.Twist.Row.Aperture.Saving.Forward.rim_gap hm hj (Finset.mem_product.mp hU).2
    exact h.read (by linarith only [h₁,show 0 < (2:ℝ)^(j-V.L) by positivity])
      (by linarith only [h₂,show 0 < (2:ℝ)^(j-V.L) by positivity])
  refine Average.constant (by positivity) fun U hU W hW => ?_
  refine (mul_le_mul' (he hU) (he hW)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem one_mean (hm : 20 ≤ V.a * 2^V.L) (hj : V.L ≤ j) (hC : 0 < C)
    (hs : S ≤ (2:ℝ)^(j-V.L)) (hy : dist y.val x.val ≤ S)
    (hc : Local.Charges β x y L t S r j C)
    {i k : Bool} (h : Average β V j x.val y.val (firstTest β N r i k) E) :
    Average β V j x.val y.val (oneTerm β x y L t S i k)
      (27*C * Contact.clock (XY.freeState β) j * amplitude (XY.freeState β) (2^j)^2 * E) := by
  have hb := (Length.Return.Active.band β).amplitude_pos (2^j)
  have ht := Clock.clock_pos β j
  have hS := hs.trans (pow_le_pow_right₀ one_le_two (Nat.sub_le ..))
  refine (h.scale (by positivity : 0 ≤ 27*C * Contact.clock (XY.freeState β) j * amplitude (XY.freeState β) (2^j)^2)).mono
    fun U hU W hW => ?_
  have hu := Current.Twist.Row.Aperture.Saving.Forward.rim_gap hm hj (Current.Twist.Row.Aperture.Saving.Forward.get_rim hU i)
  have hw := Current.Twist.Row.Aperture.Saving.Forward.rim_gap hm hj (Current.Twist.Row.Aperture.Saving.Forward.get_rim hW k)
  have h₀ := dist_nonneg.trans hy
  have h₁ : 2*S ≤ dist (get U i).val x.val := by linarith only [hu,hs,h₀]
  have h₂ : 2*S ≤ dist (get W k).val x.val := by
    linarith only [hw,hs,hy,h₀,dist_triangle (get W k).val x.val y.val,dist_comm x.val y.val]
  rw [oneTerm,firstTest,mul_left_comm (ENNReal.ofReal _)]
  exact mul_le_mul_right (count_single hc hC hS h₁ h₂) _

theorem two_mean (hC : 0 < C) (hS : S ≤ (2:ℝ)^j)
    (hc : Local.Charges β x y L t S r j C) (h : Average β V j x.val y.val (lastTest β N) E) :
    Average β V j x.val y.val (twoTerm β x y L t S)
      (27^2*C * Contact.clock (XY.freeState β) j^2 * amplitude (XY.freeState β) (2^j)^2 * E) := by
  refine (h.scale (by positivity : 0 ≤ 27^2*C * Contact.clock (XY.freeState β) j^2 * amplitude (XY.freeState β) (2^j)^2)).mono
    fun U _ W _ => ?_
  rw [twoTerm,lastTest,mul_comm (ENNReal.ofReal _)]
  exact mul_le_mul_right (count_paired hc hC hS) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse
end
