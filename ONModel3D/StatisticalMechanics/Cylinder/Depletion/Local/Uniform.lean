module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local.Average
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Limit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive volume cost for large mean prices. A sequence with vanishing
cost per site would have a stationary Gibbs limit. A fixed local clipped
distance in that limit bounds the prices in the growing windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local

open PhaseDiagram Stiffness Stem

open Filter MeasureTheory
open Color (amplitude)
open scoped Topology

variable {N : ℕ+} {β η : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

/-- A uniform bound on the mean bill under all changes of law whose
log-density is bounded by a sufficiently small multiple of the volume. -/
def Controlled (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (p : SpinSpace N)
    (d : ℕ) (k : Fin 3) (w : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ,
    ∀ P : ProbabilityMeasure (SpinConfiguration N), IsCheap ν (κ * (box (3*n)).card) P →
      (∫ σ, bill β t n d k (amplitude p σ) ∂P.toMeasure) ≤ w * (box (3*n)).card

theorem Controlled.mono {d : ℕ} {k : Fin 3} {u w : ℝ}
    (hc : Controlled β ν p d k u) (h : u ≤ w) : Controlled β ν p d k w := by
  obtain ⟨κ,hκ,n₀,h₀⟩ := hc
  exact ⟨κ,hκ,n₀,fun n hn t P hP =>
    (h₀ n hn t P hP).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩

theorem uniform (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsGibbsState β ν)
    (hp : ‖p‖ = 1) (hη : 0 < η) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (d : ℕ) (k : Fin 3) (M : ℝ),
      (∀ π : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant π →
        IsGibbsState β π → mileage β π p k d ≤ M) →
          Controlled β ν p d k (M + η + 2*T + 8*(d+1)*η) := by
  obtain ⟨T,hT,hex⟩ := exists_cheap_excess (N := N) hN hβ.le hη
  refine ⟨T,hT,fun d k M hs => ?_⟩
  unfold Controlled
  by_contra hcon
  push Not at hcon
  have hseq (j : ℕ) := hcon (1 / ((j:ℝ) + 1)) Nat.one_div_pos_of_nat j
  choose n hn t P hP hbig using hseq
  let R (j : ℕ) := 3 * n j
  let K (j : ℕ) := 1 / ((j:ℝ) + 1) * (box (R j)).card
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hRt : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun j => show n j ≤ 3*n j by omega) hnt
  have hKt : Tendsto (fun j => K j / (2 * R j + 1 : ℝ)^3) atTop (𝓝 0) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [K]
    rw [Pressure.box_card]
    push_cast
    rw [mul_div_cancel_right₀ _ (by positivity)]
  obtain ⟨π,φ,hφ,hπ⟩ := CompactSpace.tendsto_subseq fun j => averaged (P j) 0 (R j)
  have hRφ := hRt.comp hφ.tendsto_atTop
  have hnφ := hnt.comp hφ.tendsto_atTop
  have hKφ := hKt.comp hφ.tendsto_atTop
  have ht : IsTranslationInvariant π :=
    stationary_of_averages (P := P ∘ φ) (c := fun _ => 0) hRφ hπ
  have hg : IsGibbsState β π :=
    gibbs_of_averages (P := P ∘ φ) (c := fun _ => 0) (K := K ∘ φ) hν hKφ
      (fun j G hG h0 => (hP (φ j)).integral_le hG h0) hπ
  set L := bondCost β * d + 2 * ((d + 1) * T)
  have hL : 0 ≤ L := by
    have := bondCost_nonneg hβ
    positivity
  obtain ⟨Λ,hΛ⟩ := exists_clip hN hβ hg hp k d hL hη
  have hcl : Continuous fun σ : SpinConfiguration N =>
      clipped β L Λ (amplitude p σ) 0 (Pi.single k (d:ℤ)) :=
    (continuous_clipped β L Λ 0 _).comp (Color.continuous_amplitude p)
  have h₁ := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hπ)
    (BoundedContinuousFunction.mkOfCompact ⟨_, hcl⟩)).eventually_lt_const
      (hΛ.trans_le (add_le_add_left (hs π ht hg) η))
  obtain ⟨j,hj₁,hj₂,hj₃,hj₄⟩ := (h₁.and ((hKφ.eventually_lt_const hη).and
    ((hnφ.eventually (eventually_subset_box Λ)).and (hnφ.eventually (eventually_ge_atTop d))))).exists
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
    Function.comp_apply] at hj₁ hj₂ hj₃ hj₄
  have hzero (S : Finset Site) : move 0 S = S := by
    ext x
    simpa only [zero_add] using (mem_move (Λ := S) 0 x)
  rw [integral_averaged_continuous _ _ _ hcl, hzero] at hj₁
  have hcard : (0:ℝ) < (box (R (φ j))).card := by
    rw [Pressure.box_card]
    positivity
  rw [inv_mul_lt_iff₀ hcard] at hj₁
  have hk : K (φ j) ≤ η * (box (R (φ j))).card := by
    rw [Pressure.box_card]
    push_cast
    exact ((div_lt_iff₀ (by positivity)).mp hj₂).le
  have h₂ := hex ν (P (φ j)) (K (φ j)) hν (hP _) p hp
  have h₃ := mean_price hβ hν (K := K (φ j)) (hP (φ j)) hp hT (t (φ j)) hj₄ k hj₃
    (h₂ ∅).1 (η := η) (fun S => (h₂ S).2)
  have h₄ := mul_le_mul_of_nonneg_left hk (show 0 ≤ 4*((d:ℝ)+1) by positivity)
  have h₅ := hbig (φ j)
  dsimp only [K,R] at hj₁ h₃ h₄
  linarith only [hj₁,h₃,h₄,h₅]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local
end
