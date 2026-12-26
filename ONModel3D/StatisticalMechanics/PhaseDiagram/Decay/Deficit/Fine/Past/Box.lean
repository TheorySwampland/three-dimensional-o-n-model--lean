module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Count

/-! Sum the squares of the tested differences. The maximizing past observable may vary with x. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant

variable {r k q n R g : ℕ} {D U : Finset (Fin r)} {o : Site} {d : Fin r → ℕ}
  {H : Fin r → Site → Site → ℝ} {b β ρ : ℝ} {p : ℤ} {x z : Fin r → Site}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem sum_box (h : Setting β ν i j) (hρ₀ : 1 ≤ ρ) (hρ : ρ ≤ 1.0001)
    (C₀ : ℝ) (q : ℕ) (hq : 2 ≤ q) :
    ∃ n₀ : ℕ, 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ g : ℕ, 1 ≤ g → g ≤ R → (R:ℝ)/g ≤ n → ∀ p : ℤ, ∀ r ≥ 1,
        (26+q)*r*q ≤ n → ∀ (D : Finset (Fin r)) (d : Fin r → ℕ) (z : Fin r → Site),
        (∀ i ∈ D, 1 ≤ d i ∧ 8*d i ≤ g) → z ∈ choices d →
        ∀ Z : (Fin r → Site) → SpinConfiguration N → ℝ,
          (∀ x, Dual ν.toMeasure q (Z x) ∧ Measurable[past N p] (Z x)) →
          ∑ x ∈ sitesIn r p g R, mixed D (tested i j ν R (Z x)) x z ^ 2 ≤
            ((n:ℝ)^(total q*r) * rate D R d (1/32000000))^2 := by
  obtain ⟨n₀,hn₀,hp⟩ := point h hρ₀ hρ C₀ q hq
  obtain ⟨n₁,hb⟩ := exists_budget (by norm_num : (1:ℝ) ≤ 32)
  refine ⟨max n₀ n₁,by omega,fun n hn R hR hrec g hg hgr hv p r hr hm D d z hd hz Z hZ => ?_⟩
  have hR₁ : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hu : 0 < unit i j ν R := by
    have := (Growth.profile h.state h.ne).double_pos R
    unfold unit
    positivity
  have hn' : n ≤ n^5 := Nat.le_self_pow (by decide) _
  have hdn : Fintype.card (Fin r) ≤ n^5 := by
    rw [Fintype.card_fin]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 26+q)).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < q)).trans (hm.trans hn'))
  have hd' : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ (R:ℝ)/d i := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := hd a ha
    exact ⟨h₁,(one_le_div (by positivity)).mpr (Nat.cast_le.mpr (by omega))⟩
  have hw := hp n (by omega) R hR hrec (Fin r) (by simpa) (by simpa) p
  rw [Fintype.card_fin] at hw
  let B := (n:ℝ)^(power q*r)*double i j ν R^r / √(unit i j ν R)^r
  have htest (x) (hx : x ∈ sitesIn r p g R) :
      OnChoices (((n^5:ℕ):ℝ)^20) R B D d x z (tested i j ν R (Z x)) := by
    refine onChoices (by omega) hg hgr hv (fun i hi => (hd i hi).2) hx hz
      fun y v d T ht ht' => ?_
    unfold B
    rw [tested_eq (hZ x).1.tame hu,abs_div,abs_of_pos (by positivity : 0 < √(unit i j ν R)^r),
      div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hw _ (hZ x).1 (hZ x).2 y v d T ht ht') (by positivity)
  have hs := box_on (hb (n^5) (by omega)) (by simpa using hr) hdn hR₁ hd'
    (fun a _ => choices_step hz a) (o := fun _ => ![p,0,0]) (fun x hx => near hx) htest
  rw [Fintype.card_fin] at hs
  exact hs.trans (count_eq hR (fun a ha => (hd a ha).1) (double i j ν R) n q)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
