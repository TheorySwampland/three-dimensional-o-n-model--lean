module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair.Price

/-! The fixed-grid estimate for two ordinary labels, selecting just the first label when they are far apart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Estimate Resample
variable {τ : ℝ} {t : ℕ}

variable {a e : Tag f n}

theorem vacant (ho : ∀ j ∈ ({a,e} : Finset (Tag f n)), j ∉ A.except n)
    (hd : (distance a e ξ:ℤ) = |ξ a c - ξ e c|) :
    Vacant A {a,e} ξ c (width (distance a e ξ:ℝ)) a := by
  refine ⟨mem_insert_self _ _,ho _ (mem_insert_self _ _),?_,?_⟩
  · intro j hj hne
    obtain rfl : j = e := mem_singleton.1 ((mem_insert.1 hj).resolve_left hne)
    have hw := width_le (Nat.cast_nonneg (α := ℝ) (distance a j ξ))
    have hu : 12*(width (distance a j ξ:ℝ):ℤ) ≤ distance a j ξ := by exact_mod_cast hw
    omega
  · intro j hj
    exact (ho _ (mem_inter.1 hj).1 (mem_inter.1 hj).2).elim

theorem point (h : Bounds A i j ν R g W k K o P b s ε η r {a,e})
    (hd : #({a,e} : Finset (Tag f n)) = 2)
    (ho : ∀ j ∈ ({a,e} : Finset (Tag f n)), j ∉ A.except n)
    (he : 0 ≤ ε) (hk : 200 ≤ ε*k) (hm : 4 ≤ o)
    (hu : 24*(room K b:ℝ) ≤ (R/W:ℝ)^ε)
    (hξ : ξ ∈ grids A R W {a,e}) :
    |slice A i j ν R K W r {a,e} ξ| ≤
      value P (R/W:ℝ) s ε η 2 * (2 * factor (R/W:ℝ) ε (distance a e ξ)) := by
  have hx := h.scales.ratio
  have hv := value_nonneg (zero_le_one.trans h.one) (zero_le_one.trans hx) s ε η 2
  rcases le_total (distance a e ξ:ℝ) ((R/W:ℝ)^ε) with hl | hl
  · have hs := h.plain ξ
    rw [hd] at hs
    exact hs.trans (le_mul_of_one_le_right hv (by linarith [near hx he hl]))
  · obtain ⟨c,hc,hc'⟩ := direction a e ξ
    have h₁ := vacant ho hc'
    have ht := distance_le h.scales hξ (a := a) (e := e) (by simp) (by simp)
    obtain ⟨hw,hY⟩ := width_ge (hu.trans hl)
    cases a with
    | inl t =>
      have hh := h.high ξ c hc _ hw {t} (singleton_nonempty _) (by simpa using h₁)
      rw [hd,card_singleton] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (fine hx he ht hk) hv)
    | inr t =>
      have hpos := zero_lt_one.trans_le ((Real.one_le_rpow hx he).trans hl)
      have hh := h.coarse ξ c hc _ hw _ hpos hY {t} (singleton_nonempty _) (by simpa using h₁)
      rw [hd,card_singleton] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (coarse hx he ht hm hl) hv)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair
end
