module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Pair

/-! At a real angle both shifted endpoints are spaced. Apply the same cutoff to the entire family and control both insertions before pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle

open Filter MeasureTheory QFTInfra.Foundation Set
open Insertion (Tag eval vector Family)
open Half (Space gram)
open Critical.Rotation (PlaneInvariant Positive Spaced Start chart mirrorPair
  chart_injective prepend chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror planeConfigRotation
  planeRotation rotationConfigEquiv_apply AngularOrderedSplit)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l n : ℕ}
  {i j : Fin 3} {x : Config 2 k} {y : Config 2 l} {t r γ w θ : ℝ}

open Critical.Rotation (leftLabels rightLabels middleLabel positive_of_margin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (AngularPhysicalMargin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularLinkDelay angularLinkDelay_le)
variable [f.NeBot]
open ConstructiveQFT.Model.Ising3D.ScalingLimit (AngularClusterMargin)
open Critical.Rotation (pair pane)
open Long.Profile (gain)
open Insertion (price price_one)
open Real (log exp)
variable {C q b δ : ℝ} {D : AngularOrderedSplit k} {a : Fin (2*k+2) → Tag}
  {h : Limit.Joint ν η f v}

def size (k : ℕ) (B : ℝ) := (B * log (exp 1 + 1 + k)^2)^(k+1)
def decay (q : ℝ) := exp (-(log 2/2) * exp (q/16))

omit [f.NeBot] in
theorem size_ge (k : ℕ) {B : ℝ} (hB : 0 < B) : B^(k+1) ≤ size k B := by
  have hl : 1 ≤ log (exp 1 + 1 + k) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  exact pow_le_pow_left₀ hB.le (le_mul_of_one_le_right hB.le (one_le_pow₀ hl)) _

omit [f.NeBot] in
theorem spaced (hx : AngularClusterMargin i γ x) (ht : 0 < t) (htγ : t ≤ γ) :
    Spaced i t x := by
  refine ⟨fun j => (half_le_self ht.le).trans (htγ.trans (hx.1 j)),?_⟩
  intro r s hrs
  rcases hrs.lt_or_gt with e|e
  · rw [abs_sub_comm]
    exact (htγ.trans (hx.2 _ _ e)).trans (le_abs_self _)
  exact (htγ.trans (hx.2 _ _ e)).trans (le_abs_self _)

theorem insert_along (A : Family h i) (hc : Scale.Along ν η C f v) (hC : 0 < C)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (ht' : t ≤ 1) (htγ : t ≤ γ)
    (hq : 16384 * log (exp 1 + k) ≤ q) (hx : AngularClusterMargin i γ x)
    (l : Fin k → Tag) (d : Tag) :
    let U := vector h i (Fin.cons d l) (prepend i t x)
    ‖U‖ ≤ size k (price C η t) ∧
      ‖A.cut d t (price C η t*q^2) (vector h i l x) - U‖ ≤ size k (price C η t) * decay q := by
  have hp := spaced hx ht htγ
  refine ⟨?_,(A.error_along hc hC hη hη' ht ht ht' le_rfl l d hp hq).trans
    (mul_le_mul_of_nonneg_right (size_ge _ (zero_lt_one.trans_le (price_one hC hη' ht ht')))
      (Real.exp_nonneg _))⟩
  have hu := Insertion.gap_along h hc hC hη hη' ht ht' (Fin.cons d l) (hp.head ht)
  simpa only [size,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℝ) (k:ℝ)] using hu

theorem insert (A : Family h i) (hc : Scale.Control ν η C) (hC : 0 < C)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (ht' : t ≤ 1) (htγ : t ≤ γ)
    (hq : 16384 * log (exp 1 + k) ≤ q) (hx : AngularClusterMargin i γ x)
    (l : Fin k → Tag) (d : Tag) :
    let U := vector h i (Fin.cons d l) (prepend i t x)
    ‖U‖ ≤ size k (price C η t) ∧
      ‖A.cut d t (price C η t*q^2) (vector h i l x) - U‖ ≤ size k (price C η t) * decay q :=
  insert_along A (hc.along h.selected) hC hη hη' ht ht' htγ hq hx l d

def approx (E : Ends h i j D a w) (A : Family h i) (t R : ℝ) :=
  pair E.L E.R (link h i j D t 0) (link h i j D t 1) (link h i j D t 2)
    (A.cut (middleLabel a 0) t R) (A.cut (middleLabel a 1) t R)

theorem error_along (E : Ends h i j D a w) (A : Family h i) (hc : Scale.Along ν η C f v)
    (hC : 0 < C) (hη : 0 < η) (hη' : η < 1/8) (hij : i ≠ j)
    (hγ : 0 < γ) (hs : AngularPhysicalMargin D i j (2*w) γ)
    (ht : 0 < t) (ht' : t ≤ 1) (htγ : t ≤ γ)
    (hq : 16384 * log (exp 1 + k) ≤ q) (hθ : |θ| < w) :
    ‖approx E A t (price C η t*q^2) θ -
      (eval ν f v a (planeConfigRotation i j hij θ (D.reconstruct i)) : ℂ)‖ ≤
      3 * (size k (price C η t))^2 * decay q := by
  have hmem : θ ∈ Icc (-(2*w)) (2*w) := abs_le.mp (by linarith [abs_nonneg θ])
  obtain ⟨hgap,hL,hR,hfold⟩ := hs θ hmem
  obtain ⟨hl,hr⟩ := hfold t htγ
  have hh (p : Fin 3) : angularLinkDelay t p ≤ D.linkAt i j θ p i :=
    (angularLinkDelay_le ht.le p).trans (htγ.trans (hgap p))
  obtain ⟨hu,hx⟩ := insert_along A hc hC hη hη' ht ht' htγ hq hl (leftLabels a) (middleLabel a 0)
  obtain ⟨hv,hy⟩ := insert_along A hc hC hη hη' ht ht' htγ hq hr (rightLabels a) (middleLabel a 1)
  rw [approx,pair.real,E.left_real θ hθ,E.right_real θ hθ,
    left_link h hij D _ (positive_of_margin hγ hL) (hh 0),
    right_link h hij D _ (positive_of_margin hγ hR) (hh 2),
    ← middle h hij D a ht (hh 1) (positive_of_margin hγ hl) (positive_of_margin hγ hr)]
  have hdec : decay q ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (half_pos (Real.log_pos (by norm_num))).le) (Real.exp_nonneg _))
  have hsz := (norm_nonneg _).trans hu
  rw [show (3:ℝ) = 2*1+1 by norm_num]
  apply pair.error (link_bound ..) (sq_nonneg _) hdec
  · simpa only [Real.sqrt_sq hsz,one_mul] using hu
  · simpa only [Real.sqrt_sq hsz,one_mul] using hv
  · simpa only [Real.sqrt_sq hsz] using hx
  · simpa only [Real.sqrt_sq hsz] using hy

theorem error (E : Ends h i j D a w) (A : Family h i) (hc : Scale.Control ν η C)
    (hC : 0 < C) (hη : 0 < η) (hη' : η < 1/8) (hij : i ≠ j)
    (hγ : 0 < γ) (hs : AngularPhysicalMargin D i j (2*w) γ)
    (ht : 0 < t) (ht' : t ≤ 1) (htγ : t ≤ γ)
    (hq : 16384 * log (exp 1 + k) ≤ q) (hθ : |θ| < w) :
    ‖approx E A t (price C η t*q^2) θ -
      (eval ν f v a (planeConfigRotation i j hij θ (D.reconstruct i)) : ℂ)‖ ≤
      3 * (size k (price C η t))^2 * decay q :=
  error_along E A (hc.along h.selected) hC hη hη' hij hγ hs ht ht' htγ hq hθ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle
end
