module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Point.Size

/-! An additional power for each disjoint renewal mark in a cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory
open Cumulant.Model (choice record_price)
open Cumulant.Count (kernel)
open Merge (Levels)

variable {N : ℕ+} {a b : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {β ρ Y : ℝ} {n W R g : ℕ}

def Marked (a b : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n W R g : ℕ) (Y : ℝ) :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → Site} {A : Finset ι} {d : ℕ} {p : ℤ},
    2 ≤ Fintype.card ι → Fintype.card ι ≤ n → Price.Plane p g x A → 0 < d →
      Marks x (W*top (R/W)) (W*step (R/W)) d →
        |kernel a b ν x| * bonus (R/W)^d ≤
          ((n^4:ℕ):ℝ)^(3488 * Fintype.card ι) * Y^Fintype.card ι * sidePrice W x A

theorem record (h : Setting β ν a b) (hρ₀ : 1 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double a b ν) ρ C₀ R →
      ∀ g W, Rough.Scales g W R slack → Size n (R/W) →
        Marked a b ν n W R g (double a b ν R * (R/W)^ρ) := by
  obtain ⟨c,C,u,n₀,hc,hr⟩ := Cumulant.Model.record_input h slack'_pos
    (by linarith [slack'_le]) (zero_le_one.trans hρ₀) (by linarith) C₀ 1125
  refine ⟨n₀,fun n hn R hR hrec g W hs hh => ?_⟩
  have hw : 1 ≤ (W:ℝ) := by exact_mod_cast hs.w_one
  obtain ⟨J,K,hj,hk⟩ := hh.levels hw
  let L := (W:ℝ) * top (R/W)
  have hl : L ≤ R := (mul_le_mul_of_nonneg_left (top_le hh.ratio.le) (zero_le_one.trans hw)).trans_eq
    (mul_div_cancel₀ _ (by linarith))
  obtain ⟨hg,hR'⟩ := hr n hn
  intro ι _ _ x A d p hm hmn hx hd hm'
  let m := Fintype.card ι
  let P := choice slack' c u n m K L (double a b ν R * (R/L)^ρ) ρ
  obtain ⟨hp,hsmall,I,h₀,_⟩ := hR' R hR hrec L K m hl hk.low (by omega) hmn
  have he : (P.M:ℝ) = (n:ℝ)^20 := by change ((n^20:ℕ):ℝ) = _; rw [Nat.cast_pow]
  have hv : Range P W (R/W) J := by
    refine ⟨hh.ratio,hw,rfl,rfl,?_,?_,?_,?_,hρ₀,by change ρ ≤ 2; linarith⟩
    · rw [he]; exact hh.small
    · rw [he]; exact hh.large
    · rw [he]; exact hj
    · rw [he]; exact hk
  have hgap : ⌊(W:ℝ) / P.M⌋₊ ≤ g := by rw [he]; exact hh.gap hs le_rfl
  have hrp := Current.signed h.state
  have hM := (hh.more.trans hh.power).trans_eq he.symm
  have hmM := ((Nat.cast_le.mpr hmn).trans hh.power).trans_eq he.symm
  have hb := hv.bound hrp.1 hrp.2.1 hp hsmall I h₀ (Merge.mass_budget hc hp.K)
    hm le_rfl hM hmM hρ hgap hx hd hm'
  have hq := side_nonneg (W := (W:ℝ)) (x := x) (A := A)
  have ht := zero_lt_one.trans_le (bonus_one hh.ratio.le)
  have ha := ht.le.trans hv.bonus_ratio
  have hz : 0 ≤ fee P (R/W)^m * sidePrice W x A / bonus (R/W)^d := by unfold fee; positivity
  have h₁ := hb.trans (record_price hg hp hmn whole_cover whole_size.le hz)
  exact (mul_le_mul_of_nonneg_right h₁ (pow_nonneg ht.le d)).trans
    (hv.total R m ((Growth.profile h.state h.ne).double_pos R).le hh.one he hq d)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
