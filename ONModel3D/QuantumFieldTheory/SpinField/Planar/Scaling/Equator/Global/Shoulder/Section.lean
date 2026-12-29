module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Section.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Section.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The frame and thin layer tests for one affine section -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Section

open Set Tent
open scoped Topology
open scoped Classical

variable {f p : ℝ → ℝ} {x u d L M K σ : ℝ} {i j : ℕ}

theorem frame (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (j : ℕ) (hσ : σ = 1 ∨ σ = -1) :
    Frame .affine (K+2*M+K) (ratio K M) ⟨center x d j σ,f (center x d j σ)⟩
      (width d j) (factor K M*scale d j) (base f L d M x j) := by
  have ht := scale_pos hd j
  have hf := factor_ge hK hM
  have he := edges h hK hM hd hL j hσ
  refine ⟨mul_pos (zero_lt_one.trans_le hf) ht,?_,?_,height h hK hM hd hL j hσ,?_,?_⟩
  · rw [mul_assoc,margin hK hM]
    linarith only [ht,(width_bound hd j).1]
  · exact (width_bound hd j).2.trans (by linarith only [ht,mul_le_mul_of_nonneg_right hf ht.le])
  · rw [margin hK hM]
    exact he.1
  rw [margin hK hM]
  exact he.2

theorem thin (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (hσ : σ = 1 ∨ σ = -1) {z : ℂ}
    (hz : |z.re-x| ∈ Ico (node d j) (node d (j+1))) (hs : j = 0 ∨ 0 ≤ σ*(z.re-x))
    (hb : graph f L d (-M) x z.re ≤ z.im) (ha : z.im ≤ graph f L d M x z.re) :
    |z.re-center x d j σ| ≤ width d j - 2*ratio K M * (factor K M*scale d j) ∧
      |z.im-base f L d M x j z.re| ≤ (2*M*scale d j/L)*(factor K M*scale d j) := by
  have ht := scale_pos hd j
  have hl := node_step d j
  constructor
  · rw [mul_assoc,margin hK hM]
    by_cases hj : j = 0
    · subst j
      simp only [center,width,ite_true]
      linarith only [hl,hz.2,node_zero d,ht]
    have hs := hs.resolve_left hj
    have he : |z.re-x| = σ*(z.re-x) := by
      rw [← abs_of_nonneg hs,abs_mul]
      rcases hσ with rfl|rfl <;> simp
    rw [he] at hz
    rw [center,width,ite_eq_right hj,ite_eq_right hj,abs_le]
    rcases hσ with rfl|rfl <;> constructor <;> linarith only [ht,hz.1,hz.2,hl]
  have hm : 0 ≤ M := by linarith only [hM,hK]
  have hL' := hd.trans_le hL
  obtain ⟨γ,hγ,hi⟩ : ∃ γ : ℝ, (γ = 1 ∨ γ = -1) ∧
      γ*(z.re-x) ∈ Ico (node d j) (node d (j+1)) := by
    rcases le_total 0 (z.re-x) with h|h
    · exact ⟨1,.inl rfl,by rwa [one_mul,← abs_of_nonneg h]⟩
    exact ⟨-1,.inr rfl,by rwa [neg_one_mul,← abs_of_nonpos h]⟩
  rw [base,ite_eq_right (not_lt.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr hb)]
  refine (sub_le_sub ha le_rfl).trans ((thickness hm hL' hd hγ hi).trans ?_)
  calc
    _ = (2*M*scale d j/L)*scale d j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ht.le (factor_ge hK hM)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Section
end
