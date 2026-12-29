module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.WordBound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Wick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Wick.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Wick.Spaced
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Rigidity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The strict thermal line bounds give short-distance Wick growth uniformly in the word length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction NonGaussian.Pairing QFTInfra.Foundation QFTInfra.WightmanAxiom
open Collision (norm_le_radius powerKernel)
open Equator.Rigid (line)
open Equator.Projection (intrinsic)
open Equator.Projection.Entire.Energy.Insertion
open Equator.Rigid.Special.Axis

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {η : ℝ}

private theorem line_two_powers (hline : Strict (line Q) η) :
    ∃ A > (0 : ℝ), ∀ h r : ℝ, 0 < h → h ≤ 1 → h ≤ r →
      line Q r ≤ A * (h ^ ((1+η)/2 - (3/2-η)/2))^2 * r ^ (-(2*((1+η)/2))) := by
  obtain ⟨a,B,ha,hB,hg⟩ := hline.growth
  let d := (1+η)/2
  let Δ := (3/2-η)/2
  let A := B * line Q 1 / a
  refine ⟨A,div_pos (mul_pos hB (hline.positive _ one_pos)) ha,?_⟩
  intro h r hh h₁ hr
  change line Q r ≤ A * (h ^ (d-Δ))^2 * r ^ (-(2*d))
  have hr₀ : 0 < r := hh.trans_le hr
  have hd : 2*d = 1+η := by dsimp only [d]; ring
  have hΔ : 2*Δ = 3/2-η := by dsimp only [Δ]; ring
  have hz : 0 < a * (r/h) ^ (2*d) := mul_pos ha (Real.rpow_pos_of_pos (div_pos hr₀ hh) _)
  calc
    line Q r ≤ (B * (1/h) ^ (2*Δ) * line Q 1) / (a * (r/h) ^ (2*d)) := by
      apply (le_div_iff₀ hz).mpr
      rw [mul_comm (line Q r),hd,hΔ]
      exact (hg h r hh hr).1.trans (hg h 1 hh h₁).2
    _ = A * (h ^ (d-Δ))^2 * r ^ (-(2*d)) := by
      have hs : (h ^ (d-Δ))^2 = h ^ (2*d) / h ^ (2*Δ) := by
        rw [pow_two,← Real.rpow_add hh,show d-Δ + (d-Δ) = 2*d-2*Δ by ring,Real.rpow_sub hh]
      rw [Real.div_rpow zero_le_one hh.le,Real.one_rpow,Real.div_rpow hr₀.le hh.le,
        Real.rpow_neg hr₀.le,hs]
      dsimp only [A]
      field_simp [(Real.rpow_pos_of_pos hh (2*d)).ne', (Real.rpow_pos_of_pos hh (2*Δ)).ne',
        (Real.rpow_pos_of_pos hr₀ (2*d)).ne', ha.ne']

/-- A common bound on every magnetic word with pairwise time gaps at least the short scale. -/
theorem short_bound (hS : IsRawField S) (hQ : Q ∈ family S)
    (hline : Strict (line Q) η) (hm : Reconstructs Q M W) :
    ∃ Δ : ℝ, Δ < 3/4 ∧ ∃ C > (0:ℝ), ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (h : ℝ),
      0 < h → h ≤ 1 → (∀ i j, i ≠ j → h ≤ |x i 0 - x j 0|) →
      |Equator.Magnetic.kernel Q n l x| ≤ (C * h ^ (-Δ)) ^ n := by
  let d := (1+η)/2
  let Δ := (3/2-η)/2
  have hη := hline.gap
  have hd : 1/2 < d := by dsimp only [d]; linarith
  have hΔ : Δ < 3/4 := by dsimp only [Δ]; linarith
  obtain ⟨A,hA,hpair⟩ := line_two_powers hline
  obtain ⟨C,hC,hpow⟩ := Wick.power_bound hd
  refine ⟨Δ,hΔ,Real.sqrt A * C,mul_pos (Real.sqrt_pos.mpr hA) hC,?_⟩
  intro n l x h hh h₁ hx
  let t (i : Fin n) := x i 0
  have ht : Function.Injective t := by
    intro i j hij
    by_contra he
    have hp := hx i j he
    change x i 0 = x j 0 at hij
    rw [hij,sub_self,abs_zero] at hp
    exact hh.not_ge hp
  let π := Tuple.sort t
  let y := x ∘ π
  let k := l ∘ π
  have hsep (i j : Fin n) (hij : i ≠ j) : h ≤ |y i 0-y j 0| :=
    hx (π i) (π j) (π.injective.ne hij)
  have hg := ordered_gap (t ∘ π) h (Tuple.monotone_sort t) hsep
  have hi : Function.Injective y := Wick.injective hh hg
  have hp := kernel_permute (Q := Q) l (x := x) (fun _ _ he => ht (congrFun he 0)) π
  change Equator.Magnetic.kernel Q n k y = Equator.Magnetic.kernel Q n l x at hp
  rw [← hp]
  obtain ⟨hn,hu⟩ := Thermal.Crossing.word_wick hm.1 (intrinsic hm).1 (wordBound hS hQ) k y hi
  let B := sameColor k (fun i j => Equator.Magnetic.kernel Q 2 ![0,0] ![y i,y j])
  let D := sameColor k (fun i j => powerKernel d (y i) (y j))
  let R := Real.sqrt A * h ^ (d-Δ)
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hh.le _)
  have hcover (i j : Fin n) (hij : i ≠ j) : 0 ≤ B i j ∧ B i j ≤ R^2 * D i j := by
    by_cases he : k i = k j
    · have hr : h ≤ radius (y i-y j) := by
        refine (hsep i j hij).trans (le_trans ?_ (norm_le_radius (y i-y j)))
        simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (y i-y j) 0
      simp only [B,D,sameColor,he,ite_true,radial hS hQ (hi.ne hij),powerKernel,R,mul_pow,
        Real.sq_sqrt hA.le]
      refine ⟨(hline.positive _ (hh.trans_le hr)).le,?_⟩
      rw [neg_mul]
      exact hpair h _ hh h₁ hr
    simp [B,D,sameColor,he]
  have hW := (Reading.wick_cover hcover Finset.univ).2
  rw [Finset.card_univ,Fintype.card_fin] at hW
  calc
    |Equator.Magnetic.kernel Q n k y| ≤ pairSum B Finset.univ := (abs_of_nonneg hn).trans_le hu
    _ ≤ R^n * pairSum D Finset.univ := hW
    _ ≤ R^n * (C * h ^ (-d))^n :=
      mul_le_mul_of_nonneg_left (hpow n k y h hh hg) (pow_nonneg hR _)
    _ = ((Real.sqrt A * C) * h ^ (-Δ))^n := by
      rw [← mul_pow]
      congr 1
      change (Real.sqrt A * h ^ (d-Δ)) * (C * h ^ (-d)) = _
      rw [mul_mul_mul_comm,← Real.rpow_add hh,show d-Δ + -d = -Δ by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
end
