module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Stair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Approach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The vector of the exchange at the origin depends on the set only
near the origin, with an exponentially small error in every moment. It
is slim, uniformly in the set. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band (domain)
open Meet.Reading (Hilbert)
open UniqueCFT.Report (Law)
open Stress.Fixed.Gap.Report (Test)
open Spin (joint)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

private theorem root_exp {a A c : ℝ} {k n : ℕ} (hk : 0 < k) (ha : 0 ≤ a) (h : a^k ≤ A*exp (-(c*n))) :
    a ≤ max 1 A*exp (-(c/k*n)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine (pow_le_pow_iff_left₀ ha (by positivity) hk.ne').mp (h.trans ?_)
  rw [mul_pow,← Real.exp_natCast_mul,show (k:ℝ)*(-(c/k*n)) = -(c*n) by field_simp]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (le_max_right 1 A).trans (le_self_pow₀ (le_max_left 1 A) hk.ne')

private theorem weight_sum {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {L N : ℕ}
    (P : Sensor A 0 L) (σ : Ω) : ∑ y : Word A N, P.weight y σ = 1 := by
  have h := P.integral_draw (n := N) σ fun _ => 1
  simpa using h.symm

private theorem weight_integrable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N : ℕ} {ν : ProbabilityMeasure Ω} (P : Sensor A 0 L) {W : Word A N × Ω → ℝ} {M : ℝ} (hW : Test W M) :
    Integrable (fun σ => ∑ y : Word A N, P.weight y σ*W (y,σ)) ν.toMeasure :=
  integrable_finsetSum _ fun y _ => Integrable.of_bound
    ((P.weight_test y).1.mul (hW.1.comp measurable_prodMk_left)).aestronglyMeasurable M (.of_forall fun σ => by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((P.weight_test y).2 σ)).trans (hW.2 _))

/-- Two sets which agree near the origin. -/
theorem exch_near {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 1 ≤ k → ∃ c > (0:ℝ), ∃ C₁ > (0:ℝ),
      ∀ {F C B : Type} [Fintype F] [Fintype C] [Fintype B] [Nonempty F] [Nonempty C] [Nonempty B]
        [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
        [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ} {p : Letters B}
        {P : Sensor F 0 L} {K : F → Law C} {O : Sensor B 0 L} {J : F × C → B → ℝ} {δ : ℝ}
        (s : Stair ν p P K O J κ δ), δ ≤ δ₀ → ∀ (U U' : Finset Site) (n : ℕ), 16 ≤ n →
        domain n ∩ U = domain n ∩ U' → (0:Site) ∈ U → (0:Site) ∈ U' →
        MemLp (exch s U - exch s U' : Hilbert p) k p.toMeasure ∧
          lpNorm (exch s U - exch s U' : Hilbert p) k p.toMeasure ≤ C₁*exp (-(c*n)) := by
  obtain ⟨δ₀,C₀,c,hδ₀,hC₀,hc,hnear⟩ := exchange_near hν
  refine ⟨δ₀,hδ₀,fun κ hκ hκ' k hk => ?_⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨B₁,hB₁,hdec⟩ := power_decay 2 hc
  let a := 2*|Real.log κ|
  have ha : 0 ≤ a := by positivity
  let A₁ := (2*a)^j*(2*(C₀*(κ^2)⁻¹*B₁))
  have hk' : (0:ℝ) < (j+1 : ℕ) := by positivity
  refine ⟨c/2/(j+1 : ℕ),by positivity,max 1 A₁,by positivity,?_⟩
  intro F C B _ _ _ _ _ _ _ _ _ _ _ _ L p P K O J δ s hδ U U' n hn hUU h₀ h₀'
  let N := max (room U) (room U') + n + 5
  have hU : U ⊆ box (N-1) := (room_sub U).trans (Critical.Cut.box_subset (by omega))
  have hU' : U' ⊆ box (N-1) := (room_sub U').trans (Critical.Cut.box_subset (by omega))
  have hNN : N-1+1 ≤ N := by omega
  have hdom : domain n ⊆ domain N := Critical.Cut.box_subset (by omega)
  have hsmall : (mix P (coarse P K) (earlier 0)).Small N (domain N) δ₀ :=
    fun v hv => (s.small N (by omega) v hv).trans hδ
  obtain ⟨W,hW,hW₀,hWm,hWb⟩ := hnear hκ hκ' s.fine s.rough hn hdom hsmall U
    (hU.trans (Critical.Cut.box_subset (by omega))) h₀
  obtain ⟨W',hW',hW₀',hWm',hWb'⟩ := hnear hκ hκ' s.fine s.rough hn hdom hsmall U'
    (hU'.trans (Critical.Cut.box_subset (by omega))) h₀'
  have hc₁ := (centered_swap hκ hκ' s.fine s.rough hU 0).mono hNN
  have hc₂ := (centered_swap hκ hκ' s.fine s.rough hU' 0).mono hNN
  let X := fun (z : Site → F × C) (σ : Ω) => swapAt P (coarse P K) U 0 z σ - swapAt P (coarse P K) U' 0 z σ
  have hX : Local N X := hc₁.toLocal.sub hc₂.toLocal
  have hb (z : Site → F × C) (σ : Ω) : |X z σ| ≤ W ((box N).restrict z,σ) + W' ((box N).restrict z,σ) := by
    have h₁ := hWb z σ
    have h₂ := hWb' z σ
    rw [hUU] at h₁
    exact (abs_sub_le_iff.mpr (by
      have e₁ := abs_le.mp h₁
      have e₂ := abs_le.mp h₂
      exact ⟨by linarith only [e₁.1,e₂.2],by linarith only [e₁.2,e₂.1]⟩))
  have he : exch s U - exch s U' = s.report.vector (drop (duo P K) O J N X) := by
    rw [exch_eq s h₀ hU hNN,exch_eq s h₀' hU' hNN,drop_sub,
      s.report.vector_sub (drop_local s.under hc₁.toLocal) (drop_local s.under hc₂.toLocal)]
  rw [he]
  obtain ⟨a₁,a₂⟩ := s.report.vector_moment (drop_local s.under hX) (Nat.succ_pos j)
  refine ⟨a₁,root_exp (Nat.succ_pos j) lpNorm_nonneg (a₂.trans ((drop_moment s.under hX (j+1)).trans ?_))⟩
  have hi := weight_integrable (ν := ν) (duo P K) hW
  have hi' := weight_integrable (ν := ν) (duo P K) hW'
  have hpow {x y : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (hy : 0 ≤ y) (hya : y ≤ a) {t : ℝ} (ht : |t| ≤ x+y) :
      |t|^(j+1) ≤ (2*a)^j*(x+y) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ht.trans (by linarith only [hxa,hya])) j) ht
      (abs_nonneg _) (by positivity)
  calc
    _ ≤ ∫ σ, (2*a)^j*(∑ y : Word (F × C) N, (duo P K).weight y σ*W (y,σ) +
        ∑ y : Word (F × C) N, (duo P K).weight y σ*W' (y,σ)) ∂ν.toMeasure := by
      refine integral_mono_of_nonneg (.of_forall fun σ => sum_nonneg fun y _ =>
        mul_nonneg ((duo P K).weight_pos y σ).le (by positivity)) ((hi.add hi').const_mul _)
          (.of_forall fun σ => ?_)
      dsimp only
      rw [← sum_add_distrib,mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_add,mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ((duo P K).weight_pos y σ).le
      have h := hb (extend y) σ
      rw [restrict_extend] at h
      exact hpow (hW₀ _) ((le_abs_self _).trans (hW.2 _)) (hW₀' _) ((le_abs_self _).trans (hW'.2 _)) h
    _ ≤ (2*a)^j*(C₀*(κ^2)⁻¹*(1+(n:ℝ))^2*exp (-(c*n)) + C₀*(κ^2)⁻¹*(1+(n:ℝ))^2*exp (-(c*n))) := by
      rw [integral_const_mul,integral_add hi hi']
      exact mul_le_mul_of_nonneg_left (add_le_add hWm hWm') (by positivity)
    _ = (2*a)^j*(2*(C₀*(κ^2)⁻¹*((1+(n:ℝ))^2*exp (-(c*n))))) := by ring
    _ ≤ (2*a)^j*(2*(C₀*(κ^2)⁻¹*(B₁*exp (-(c/2*n))))) := by
      have h₁ : 0 ≤ C₀*(κ^2)⁻¹ := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hdec n (Nat.cast_nonneg n)) h₁) zero_le_two) (by positivity)
    _ = _ := by simp only [A₁]; ring

/-- The vectors of all exchanges are slim. -/
theorem exch_slim {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ {F C B : Type} [Fintype F] [Fintype C] [Fintype B] [Nonempty F] [Nonempty C] [Nonempty B]
        [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
        [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ} {p : Letters B}
        {P : Sensor F 0 L} {K : F → Law C} {O : Sensor B 0 L} {J : F × C → B → ℝ} {δ : ℝ}
        (s : Stair ν p P K O J κ δ), δ ≤ δ₀ → ∀ U : Finset Site,
        Slim s.report.entries_pos (2*k) d D (exch s U) := by
  obtain ⟨δ₁,hδ₁,h₁⟩ := exch_near hν
  obtain ⟨δ₂,hδ₂,h₂⟩ := approach hν
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun κ hκ hκ' k hk => ?_⟩
  obtain ⟨c,hc,C₁,hC₁,h₁⟩ := h₁ κ hκ hκ' (2*k) (by omega)
  obtain ⟨d,hd,C₂,hC₂,h₂⟩ := h₂ k hk c hc 13
  let a := 2*|Real.log κ|
  let M := max 1 (a^(4*k))
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨d,hd,C₂*(C₁+M),by positivity,?_⟩
  intro F C B _ _ _ _ _ _ _ _ _ _ _ _ L p P K O J δ s hδ U
  by_cases h₀ : (0:Site) ∈ U
  · let V (R : ℕ) := domain (R+16) ∩ U
    have hV (R : ℕ) : V R ⊆ box (R+12) := inter_subset_left.trans (Critical.Cut.box_subset (by omega))
    have hz (m : ℕ) : (0:Site) ∈ box m := by simp [box,Fintype.mem_piFinset]
    have hV₀ (R : ℕ) : (0:Site) ∈ V R := mem_inter.mpr ⟨hz _,h₀⟩
    have hs (R : ℕ) := centered_swap hκ hκ' s.fine s.rough (hV R) 0
    refine h₂ (H := fun R => drop (duo P K) O J (R+13) (swapAt P (coarse P K) (V R) 0)) s.report
      (hδ.trans (min_le_right _ _)) hC₁.le hM (fun R _ => drop_centered s.under (hs R)) (fun R _ => ?_)
      fun R _ => ?_
    · refine (drop_moment s.under (hs R).toLocal (4*k)).trans ?_
      have hle (σ : Ω) : ∑ y : Word (F × C) (R+13), (duo P K).weight y σ*
          |swapAt P (coarse P K) (V R) 0 (extend y) σ|^(4*k) ≤ a^(4*k) := by
        calc
          _ ≤ ∑ y : Word (F × C) (R+13), (duo P K).weight y σ*a^(4*k) := sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
              (swap_bound hκ hκ' s.fine s.rough (hV R) (hV₀ R) _ σ) _) ((duo P K).weight_pos y σ).le
          _ = _ := by rw [← sum_mul,weight_sum,one_mul]
      refine le_trans ?_ (le_max_right 1 _)
      have h := integral_mono_of_nonneg (μ := ν.toMeasure) (.of_forall fun σ => sum_nonneg fun y _ =>
        mul_nonneg ((duo P K).weight_pos y σ).le (by positivity)) (integrable_const (a^(4*k))) (.of_forall hle)
      simpa using h
    · rw [← exch_eq s (hV₀ R) (hV R) le_rfl]
      have h := h₁ s (hδ.trans (min_le_left _ _)) U (V R) (R+16) (by omega)
        (by rw [← inter_assoc,inter_self]) h₀ (hV₀ R)
      refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁.le)⟩
      push_cast
      nlinarith only [hc]
  · rw [exch,ite_eq_right h₀]
    exact Slim.zero.mono le_rfl (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
