module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Normalize

/-! The pointwise merging estimate for an Appell polynomial against a past test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant Cumulant.Model
open Mirror.Merge (Levels)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x z : ι → Site} {τ d : ι → ℕ}
  {g : ι → ℝ} {P : Param} {p : ℤ}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {β C : ℝ}
  {ε c L b ρ Z₀ : ℝ} {a n J m q : ℕ} {Z : SpinConfiguration N → ℝ}

theorem record (h : Setting β ν i j) (hg : Large ε c a n)
    (hP : (choice ε c a n (m*q) J L b ρ).Fits)
    (I : Input β i j ν C (choice ε c a n (m*q) J L b ρ))
    (h₀ : ∀ y, link ν.toMeasure (amp i j y) (amp i j y) ≤ C * (choice ε c a n (m*q) J L b ρ).size 0 ^ 2)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 2) (hε : ε ≤ 1/4) (hc : 1125 ≤ c)
    (hl : Levels ((n:ℝ)^20) L J) (hn : c*(q:ℝ)^6*(a:ℝ)^6 ≤ n)
    (hm : m*q ≤ n) (hd : (26+q) * Fintype.card ι ≤ m) (hr : 1 ≤ Fintype.card ι)
    (hs : Plan x z τ d g (n^20) L ε J) (hx : ∀ U, Zone ((n:ℝ)^20) L p (shifted x z U))
    (hz : Dual ν.toMeasure q Z) (he : Measurable[past N p] Z)
    (hw : ∀ t s, Reach (frame (choice ε c a n (m*q) J L b ρ) x ∅) 0 J
      (initial {block ι}) t s → cost ((n^20:ℕ):ℝ) L ρ ε J t s ≤ Z₀) :
    |alt (pending τ 0) (fun U => sample i j ν Z {block ι} (shifted x z U))| ≤
      (n:ℝ) ^ (48*m+11*(m*q)) * b ^ Fintype.card ι * (L / ((n:ℝ) ^ 20) ^ J) ^ (ρ * Fintype.card ι) *
        Z₀ * ∏ k, g k := by
  let P := short (choice ε c a n (m*q) J L b ρ) m
  have hq := hz.order
  rw [add_mul] at hd
  have hr' := Nat.mul_le_mul_left q hr
  have hm₀ : 1 ≤ m := by omega
  have hm₁ : m ≤ m*q := by have := Nat.mul_le_mul_left m hq; omega
  have hm₂ := hm₁.trans hm
  have hp : P.Fits := fits_short hP hm₀ hm₁
  have hL : 0 < L := hP.L
  have hb : 0 < b := hP.β
  have hG := large_mul hg hq hn
  have hQ : (rated P (a*m)).Fits := by
    unfold P; rw [rated_short]; exact hG.fits hm₀ hm₂ hL hb hP.ρ
  have hS : (rated P (a*m)).Small := by
    unfold P; rw [rated_short]; exact hG.small hm₀ hm₂ hρ'
  have hk : P.K = a*m*q := (Nat.mul_assoc _ _ _).symm
  have hi := Current.signed h.state
  let f := fun v => Ratio.Trace.Shift.stationary hi.1 v
  have hu := Choice.relax_good (view_zero hi.1 hp (input_short I m) f x z)
    (promote hp hQ hq hk) hQ.gain_le
  have ht : Room P ι := room hP hq hε hc hm₀ (by omega) hl
  have hv := probes (a := i) (b := j) (hm := f) (x := x) (z := z) h.state hp ht hQ hk
    (by change q*(Fintype.card ι+1) ≤ 2*m; rw [mul_add]; omega)
    (by simpa only [P,short,choice,Nat.cast_pow] using hx) hz he
  have hinc : ∀ k, ∃ B ∈ ({block ι} : Finset _), some k ∈ B :=
    fun k => ⟨_,mem_singleton_self _,full_contains k⟩
  have hnum : ∑ B ∈ ({block ι} : Finset _), #B ≤ m := by rw [sum_singleton,block_card]; omega
  have hj : (P.M:ℝ)^P.J ≤ P.L := by simpa only [P,short,choice,Nat.cast_pow] using hl.low
  have ha := sample_probe (input_short I m) hp hQ hS hi.2.1 h₀ hρ hj
    (by change 26 * Fintype.card ι ≤ m; omega) (full_family hr) hinc hnum (hs.price hp)
    hs.side hs.clear hu hv hw
  have hn₀ : 0 < (n:ℝ) := by linarith [hg.base]
  have hn₁ : 0 ≤ Z₀ := le_trans (by unfold cost; positivity) (hw 0 _ .start)
  have hn₂ : 0 ≤ ∏ k, g k := prod_nonneg fun k _ => hs.gain k
  have ht' : (choice ε (c*(q:ℝ)^6) a n m J L b ρ).Fits := by rw [← rated_short]; exact hQ
  have hh := record_price hG ht' hm₂ hinc hnum
    (Z₀ := (2*(96*(P.K:ℝ)^5))^Fintype.card ι * (∏ k, g k) * Z₀) (by positivity)
  rw [← rated_short] at hh
  refine ha.trans (hh.trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_power hg hm (by omega : Fintype.card ι ≤ m*q)) hn₂)
    hn₁) (by positivity)) ?_
  rw [pow_add]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
