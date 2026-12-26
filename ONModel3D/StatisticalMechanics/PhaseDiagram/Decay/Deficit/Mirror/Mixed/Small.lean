module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Scale

/-! The full mixed estimate for a narrow cumulant block. One coarse endpoint suffices,
including blocks of two or three endpoints where the unweighted square sum is singular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset
open MeasureTheory
open Cumulant.Count (Narrow level level_le level_far kernel one_le_scale last_scale grid
  side side_le side_pos card_grid)

variable {ι : Type} {W k : ℕ} {a : ι} {x : ι → Site} {o : Site}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β ρ : ℝ}

/-- Cancel the number of anchor cells using the reduced fiber count. -/
theorem class_product {W R b A C q : ℝ} {d : ℕ} (hw : 0 < W) (hr : 0 < R) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hq : 1 ≤ q) (hd : 2 ≤ d) (hρ : ρ ≤ 1.0001) :
    A * (2*(W/q)/W)^3 * (27*q^3 * (C * (b*(R/(W/q))^ρ)^(2*d) * (W/q)^(3*d))) ≤
      216 * A * C * ((b*(R/W)^ρ)^(2*d) * W^(3*d)) * q⁻¹ := by
  have hq₀ := zero_lt_one.trans_le hq
  calc _ = ((2*(W/q)/W)^3 * (27*q^3)) * A * C *
            ((b*(R/(W/q))^ρ)^(2*d) * (W/q)^(3*d)) := by ring
    _ ≤ _ := by
      rw [volume_cancel hw hq₀, mul_assoc _ _ q⁻¹]
      exact mul_le_mul_of_nonneg_left (scale_gain hw hr hq hd hρ) (by positivity)

theorem small_sum (h : Setting β ν i j) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, ∃ B ≥ (1:ℝ), 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R →
      IsRecord (double i j ν) ρ C₀ R → ∀ W : ℕ, 1 ≤ W → W ≤ R →
        ∀ (ι Y : Type) [Fintype ι] [DecidableEq ι] [DecidableEq Y],
          2 ≤ Fintype.card ι → Fintype.card ι ≤ n → ∀ (X : Finset (ι → Site))
            (p : (ι → Site) → Y) (C : Finset ι) (o : ι → Site),
            C.Nonempty → Fixed X p C →
            (∀ x ∈ X, ∀ a ∈ C, ∀ c, |(x a c:ℝ) - o a c| ≤ W) → (∀ x ∈ X, Narrow W x) →
            mass X p (kernel i j ν) ^ 2 ≤ 3456 * (3*(W:ℝ))^(3*#C) * (B*n)^(3006*Fintype.card ι) *
              ((double i j ν R * (R/W)^ρ)^(2*Fintype.card ι) * (W:ℝ)^(3*Fintype.card ι)) := by
  obtain ⟨n₀,B,hB,h₀,hcl⟩ := level_sum h hρ₀ hρ C₀
  refine ⟨n₀,B,hB,h₀,fun n hn R hR hrec W hw hwr ι Y _ _ _ hd hdn X p C o hc hf hx hN => ?_⟩
  obtain ⟨a,ha⟩ := hc
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hd
  obtain ⟨b,hb⟩ := exists_ne a
  have hw₁ : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  have hw₀ := zero_lt_one.trans_le hw₁
  have hr₀ : 0 < (R:ℝ) := by exact_mod_cast hR
  have hz := (Growth.profile h.state h.ne).double_pos R
  let A := (3*(W:ℝ))^(3*#C)
  let B' := (B*n)^(3006*Fintype.card ι)
  let δ := (double i j ν R * (R / W:ℝ)^ρ)^(2*Fintype.card ι) * (W:ℝ)^(3*Fintype.card ι)
  have ha₀ : 0 ≤ A := by unfold A; positivity
  have hb₀ : 0 ≤ B' := by unfold B'; positivity
  have hd₀ : 0 ≤ δ := by unfold δ; positivity
  have he (k : ℕ) (hk : k ≤ Nat.log 2 W) :
      mass (X.filter (fun x => level W x = k)) p (kernel i j ν) ^ 2 ≤
        216 * A * B' * δ * (1/2:ℝ)^k := by
    let Z := X.filter (fun x => level W x = k)
    have hsub : Z ⊆ X := filter_subset _ _
    have hm (x) (ht : x ∈ Z) : level W x = k := (mem_filter.1 ht).2
    have hs := hcl n hn R hR hrec W hw hwr ι hd hdn a (o a) Z
      (fun x ht => hx x (hsub ht) a ha) (fun x ht => hN x (hsub ht)) k hk hm
    have he' (x) (ht : x ∈ Z) : Narrow (W/2^k) x := by
      rw [← hm x ht]
      exact level_narrow (hN x (hsub ht))
    have h₂ := (hf.mono hsub).card_narrow hw₁
      (show 1 ≤ 2*((W:ℝ)/2^k) by linarith [one_le_scale hw hk])
      (o := o) (fun x ht => hx x (hsub ht)) ha hb.symm (fun x ht => he' x ht a b)
    refine (mass_sq_le _ fun i _ => h₂ i).trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
    rw [one_div, inv_pow]
    exact class_product hw₀ hr₀ ha₀ hb₀ (one_le_pow₀ one_le_two) hd hρ
  refine (mass_dyadic (by positivity) (fun x _ => level_le W x) he).trans_eq ?_
  change 16 * (216*A*B'*δ) = 3456*A*B'*δ
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
