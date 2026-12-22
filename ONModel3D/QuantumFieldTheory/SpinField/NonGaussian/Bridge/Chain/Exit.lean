module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Window

/-! Remove a spatial exit from the common window. The coefficient of one lost path is bounded before the other paths are sampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

open scoped Classical
variable {w : I → ℝ}

def select (P : List I → Prop) (b : Kernel I) : Kernel I := fun u => if P u then b u else 0

def kept (P : List I → Prop) (a b : I) :=
  ∑' u : List I, if P u then ordinary g 1 a b u else 0

def windowMass (P : List I → Prop) (w : I → ℝ) :=
  ∑ a, ENNReal.ofReal (w a) * ∑ b, ENNReal.ofReal (w b) * kept g P a b

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem split_select (P : List I → Prop) (b : Kernel I) :
    b = select P b + select (fun u => ¬P u) b := by
  funext u
  by_cases h : P u <;> simp [select,h]

theorem clip_eq (P : List I → Prop) (w : I → ℝ) :
    act (select P (mix g w w)) (Z g) 1 = Z g 1 * windowMass g P w := by
  have he (u : List I) :
      select P (mix g w w) u * integrate u (Z g) 1 =
        Z g 1 * (∑ a, ENNReal.ofReal (w a) * ∑ b,
          ENNReal.ofReal (w b) * (if P u then ordinary g 1 a b u else 0)) := by
    by_cases h : P u
    · simp only [select,ite_eq_left h,mix,Finset.sum_mul,mul_assoc,bare_vacuum]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp [h,select]
  rw [act]
  simp only [he,ENNReal.tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  unfold windowMass kept
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [ENNReal.tsum_mul_left,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp only [ENNReal.tsum_mul_left]

theorem mix_vacuum (hw : 0 ≤ w) (hq : 0 ≤ q) (hQ : q ≤ 1) :
    act (mix g w w) (Z g) q = Z g q * ENNReal.ofReal (variance g w q) := by
  have h := iterate_eq g hw 1 hq hQ
  rw [obs,family_one] at h
  exact h

theorem variance_mono (hw : 0 ≤ w) (h : r ≤ q) : variance g w r ≤ variance g w q := by
  rw [← family_one,← family_one]
  exact family_mono g hw _ h

theorem mix_cap (hw : 0 ≤ w) (s : I → ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    act (mix g w w) (Z g) s ≤ ENNReal.ofReal (variance g w 1) * Z g s := by
  rw [mix_vacuum g hw hs hu,mul_comm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (variance_mono g hw hu)) _

theorem window_split (hw : 0 ≤ w) (P : List I → Prop) :
    ENNReal.ofReal (variance g w 1) =
      windowMass g P w + windowMass g (fun u => ¬P u) w := by
  have ht := congrArg (fun b => act b (Z g) 1) (split_select P (mix g w w))
  rw [mix_vacuum g hw zero_le_one le_rfl,split,clip_eq,clip_eq,← mul_add] at ht
  exact (ENNReal.mul_right_inj (Z_pos g 1).ne' (Z_top g 1)).mp ht

theorem kept_split (P : List I → Prop) (a b : I) :
    ENNReal.ofReal (response g 1 a b) = kept g P a b + kept g (fun u => ¬P u) a b := by
  rw [← ordinary_total g zero_le_one,kept,kept,← tsum_add]
  exact tsum_congr fun u => by by_cases h : P u <;> simp [h]

theorem kept_gap (P : List I → Prop) {r : ℝ≥0∞}
    (h : ENNReal.ofReal (response g 1 a b) ≤ kept g P a b + r) :
    kept g (fun u => ¬P u) a b ≤ r := by
  have ht := kept_split g P a b
  have hn : kept g P a b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_self_add.trans_eq ht.symm)
  rw [ht] at h
  exact (ENNReal.add_le_add_iff_left hn).mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
