module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Zero.Low

/-! The square sum on a diameter scale in the entire cube of the record,
positive/bulk.md (4). No thin-layer gain is needed in this enlarged domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero

open Finset MeasureTheory Cumulant.Count
open Terminal (baseJet)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r k : ℕ} {ρ : ℝ}

/-- Exponent of the square norm on a full dyadic part. -/
def power (ρ : ℝ) (r : ℕ) : ℝ := (ρ - 3/2) * r + 3/2

/-- The square sum bound applies to any finite collection of tuples in the cube. -/
def Box (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (ρ C : ℝ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ 3 → ∀ k ≤ Nat.log 2 R, ∀ X : Finset (Fin r → Site),
    (∀ x ∈ X, ∀ a c, |(x a c:ℝ)| ≤ R) → (∀ x ∈ X, level R x = k) →
      ∑ x ∈ X, baseJet i j ν R x ^ 2 ≤ (C * ((2:ℝ)^k)^power ρ r)^2

theorem jet_square (hY : 0 < unit i j ν R) (x : Fin r → Site) :
    baseJet i j ν R x ^ 2 = kernel i j ν x ^ 2 / unit i j ν R ^ r := by
  have h : baseJet i j ν R x = kernel i j ν x / √(unit i j ν R)^r := by
    have he := cumulant_scale ν.toMeasure √(unit i j ν R) (fun a => amp i j (x a)) univ
    rw [card_univ,Fintype.card_fin] at he
    exact he
  rw [h, div_pow, ← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt hY.le]

theorem box (h : Setting β ν i j) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R → Box i j ν R ρ C := by
  classical
  obtain ⟨n₀,A,hn₀,hA,cellSum⟩ := cell_sum h hρ₀ hρ C₀
  let n := max n₀ 3
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn₀.trans (le_max_left n₀ 3)
  have hAn : 1 ≤ A * n := by nlinarith
  let D := (A * n)^(3006 * 3)
  have hD : 1 ≤ D := one_le_pow₀ hAn
  refine ⟨√(27*D),Real.le_sqrt_of_sq_le (by linarith),?_⟩
  intro R hR hrec r h₂ h₃ k hk X hX hlev
  have hR₀ : (0:ℝ) < R := by exact_mod_cast hR
  have hR₁ : 1/(R:ℝ) ≤ 1 := (div_le_one hR₀).mpr (by exact_mod_cast hR)
  have hb := (Growth.profile h.state h.ne).double_pos R
  have hY : 0 < unit i j ν R := by unfold unit; positivity
  have hq : (1:ℝ) ≤ 2^k := one_le_pow₀ one_le_two
  let a : Fin r := ⟨0,by omega⟩
  let σ := ((2:ℝ)^k)^((ρ - 3/2) * r)
  have hshare : share R (double i j ν R) ρ 1 3 (thin (Fin r) univ) r k ≤
      unit i j ν R ^ r * σ ^ 2 := by
    have h₁ := share_le (ρ := ρ) (d := r) (v := 0) (v' := 0) (θ := thin (Fin r) univ)
      hR₀ hb one_pos (show (0:ℝ) < 3 by norm_num) le_rfl
      (by simpa using thin_nonneg (univ : Finset (Fin r))) le_rfl (by norm_num) hq
    simpa only [share,unit,partSize,σ,Real.rpow_zero,one_mul,add_zero] using h₁
  have block (o : Site) :
      ∑ x ∈ X with Cumulant.Count.cell R k (x a) = o, baseJet i j ν R x ^ 2 ≤ D * σ^2 := by
    let U := X.filter (fun x => Cumulant.Count.cell R k (x a) = o)
    have hx (x) (h : x ∈ U) := hX x (mem_filter.mp h).1
    have hc := cellSum n (le_max_left _ _) R hR hrec (Fin r) (by simpa using h₂)
      (by rw [Fintype.card_fin]; exact h₃.trans (le_max_right _ _))
      univ a a (-(R:ℝ)-1) 1 3 hR₁ (by linarith) k o U hx
      (fun _ _ _ ht => absurd (mem_univ _) ht) (fun x hx' => by
        have := abs_le.mp (hx x hx' a 0)
        constructor <;> linarith [show (1:ℝ) ≤ R by exact_mod_cast hR])
      (fun x hx' => ⟨hlev x (mem_filter.mp hx').1,(mem_filter.mp hx').2⟩) hk
    rw [Fintype.card_fin] at hc
    simp only [jet_square hY, ← sum_div]
    rw [div_le_iff₀ (by positivity)]
    refine hc.trans ?_
    calc _ ≤ (A*n)^(3006*r) * (unit i j ν R ^ r * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hshare (by positivity)
      _ ≤ D * (unit i j ν R ^ r * σ ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hAn (Nat.mul_le_mul_left _ h₃)) (by positivity)
      _ = _ := by ring
  rw [← sum_fiberwise_of_maps_to (g := fun x => Cumulant.Count.cell R k (x a)) (t := grid k)
    (fun x hx => cell_mem hR hk (hX x hx a))]
  refine (sum_le_card_nsmul _ _ (D * σ^2) fun o _ => block o).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_grid k) (by positivity : 0 ≤ D * σ^2)).trans_eq ?_
  have he : (((2:ℝ)^k)^(3/2:ℝ))^2 = ((2:ℝ)^k)^3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [power,Real.rpow_add (by positivity),mul_pow,Real.sq_sqrt (by positivity),mul_pow,he]
  unfold σ
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero
end
