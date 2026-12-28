module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Grid
import Mathlib.Tactic.FieldSimp

/-!
# Moment recursion on a sparse three-dimensional array
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


open Displacement.Odd (width count cell reach)

variable {ι : Type} [Fintype ι] [Nonempty ι] {c : ι → Site} {U V δ : ℝ} {d b : ℕ}

omit [Nonempty ι] in
theorem translate_normalized (d : ℕ) (p : ℝ) (r s : ℕ) (c : ι → Site) (X : Observable)
    (w : ι → ℝ) (i : ↥(box d)) :
    shift (cell s i.val) (normalized p r s c X w) =
      (size ι p r s)⁻¹ • ∑ j, w j • shift (grow d s c (i,j)) X := by
  funext ω
  simp only [normalized, reading, shift, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  have he : QFTInfra.LatticeMaximalCorrelation.translate (grow d s c (i,j)) ω =
      QFTInfra.LatticeMaximalCorrelation.translate (c j)
        (QFTInfra.LatticeMaximalCorrelation.translate (cell s i.val) ω) := by
    funext u
    exact congrArg ω (add_assoc _ _ _)
  rw [he]

theorem Grid.off_diagonal (h : Grid p U V r s c X) (hX : Source p K r X)
    (hC : Costs b C A) (hr : b ≤ r) {i j : ↥(box d)} (hij : i ≠ j)
    {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    pairing (width d * s)
      (shift (cell s i.val) (normalized p r s c X u))
      (shift (cell s j.val) (normalized p r s c X v)) ≤ C^2 * (K*K) := by
  have hr' : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (hC.lower.trans hr)
  have hs := hr'.trans_le h.radius
  have hR := Nat.mul_le_mul_right s (Odd.width_ge d)
  have hg (k : ↥(box d)) (l : ι) : grow d s c (k,l) ∈ box (width d * s) :=
    Cut.box_subset (Nat.sub_le _ _) (h.grow_center d _)
  have hh (k l) : |pairing (width d*s) (shift (grow d s c (i,k)) X) (shift (grow d s c (j,l)) X)| ≤
      C^2 * (prediction X s * prediction X s) :=
    hC.predictions (hr.trans h.radius) hR (hg _ _) (hg _ _) (h.separation hs hij _ _)
      (hX.toLocal.mono h.radius) (hX.toLocal.mono h.radius)

  rw [translate_normalized, translate_normalized, pairing_smul, ← mul_inv]
  have hz := size_pos (ι := ι) p hr' hs
  rw [inv_mul_le_iff₀ (mul_pos hz hz)]
  refine (pairing_terms hu hv (fun _ => hX.bounded.translate _)
    (fun _ => hX.bounded.translate _) hh).trans ?_
  have hp := hX.prediction_le s h.radius
  have hn := prediction_nonneg X s
  have he := mul_le_mul hp hp hn (hn.trans hp)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (sq_nonneg C)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_
  unfold size
  exact le_of_eq (by ring)

private theorem rescale {a : ℝ} (ha : 0 < a)
    (h : normMoment r k X ≤ a^k*B) : normMoment r k (a⁻¹ • X) ≤ B := by
  rw [normMoment_smul, abs_of_pos (inv_pos.mpr ha), inv_pow, inv_mul_le_iff₀ (pow_pos ha _)]
  exact h

theorem Grid.grow (h : Grid p U V r s c X) (hX : Source p K r X)
    (hC : Costs b C A) (hr : b ≤ r) (hB : Budget d p C K U V δ) :
    Grid p U V r (width d * s) (Posterior.grow d s c) X := by
  let _ : Nonempty ↥(box d) := ⟨⟨0,origin_mem _⟩⟩
  let R := width d * s
  let x := fun i : ↥(box d) => cell s i.val
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) (hC.lower.trans (hr.trans h.radius))
  have hR := Nat.mul_le_mul_right s (Odd.width_ge d)
  have hx (i : ↥(box d)) : x i ∈ box R := Odd.cell_mem _ i.property
  have hx' : Pairwise fun i j => 16*(s:ℝ) < dist (x i) (x j) := by
    intro i j hij
    refine lt_of_le_of_lt ?_ (Odd.cell_separated hs
      (show i.val ≠ j.val from fun h => hij (Subtype.ext h)))
    exact_mod_cast (by omega : 16*s ≤ 16*(2*s))
  have he : (Fintype.card ↥(box d):ℝ) = count d := by rw [Fintype.card_coe, count]
  refine ⟨h.radius.trans (by omega), h.grow_center d, ?_, ?_⟩
  · intro w hw
    let F (i : ↥(box d)) := normalized p r s c X (fun j => w (i,j))
    have hf (i) : Local s (F i) := h.local hX.toLocal _
    rw [normalized_grow]
    apply rescale (factor_pos _ _)
    refine (square_le (F := fun i => shift (x i) (F i))
      (fun i => (hf i).bounded.translate _)
      (fun i => (hC.moment (hr.trans h.radius) hR (hx i) (hf i) 2).trans
        (mul_le_mul_of_nonneg_left (h.square _ (fun j => hw (i,j))) hC.pos.le))
      (mul_nonneg (sq_nonneg C) (mul_self_nonneg K)) ?_).trans ?_
    · exact fun i j hij => h.off_diagonal hX hC hr hij (fun k => hw (i,k)) (fun k => hw (j,k))
    · rw [he]
      exact hB.second
  · intro w hw
    rw [normalized_grow]
    apply rescale (factor_pos _ _)
    refine (hC.twelfth_le (hr.trans h.radius) hR hx hx' (fun _ => h.local hX.toLocal _)
      (fun i => h.twelfth _ (fun j => hw (i,j)))
      (fun i => h.square _ (fun j => hw (i,j))) hB.small).trans ?_
    rw [he]
    exact hB.twelfth

theorem array (hX : Source p K r X) (hC : Costs b C A) (hr : b ≤ r)
    (hB : Budget d p C K U V δ) (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (c : I → Site),
      Grid p U V r ((width d)^n*r) c X := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, Grid.base hX
      (by have := hC.lower; omega) hB⟩
  | succ n ih =>
    obtain ⟨I, hI, hn, f, hf⟩ := ih
    rw [pow_succ', mul_assoc]
    exact ⟨↥(box d) × I, inferInstance, ⟨(⟨0,origin_mem _⟩,Classical.arbitrary I)⟩, _,
      hf.grow hX hC hr hB⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
