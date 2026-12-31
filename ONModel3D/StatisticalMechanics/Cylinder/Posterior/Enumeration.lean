module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Exceptional
public import ONModel3D.StatisticalMechanics.Cylinder.Scatter.Amplitude

/-! Pay for all candidate box families before observing the sign path.
Only the continuous price majorants and the event of insufficient
amplitudes need to be integrated. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram
open Stiffness.Frozen (success success_le)
open Scalar (cells spreadCount)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
  {r R k : ℕ} {A : Finset (Finset Site)} {β δ m t e : ℝ}
  {x y : T} {p : Site →+ T} {v : Spin N} {g : T → ℝ}

namespace Family

variable (hf : Family r R k A)

include hf in
theorem quarter {C S : Finset Site} (hC : C ∈ A) (hs : S ⊆ C) (hk : k ≤ 4*S.card) :
    k * r^3 ≤ (cells r S).card ∧ (cells r S).card ≤ k * (2*r+1)^3 := by
  obtain ⟨he,hsep,_⟩ := hf.good C hC
  rw [Scalar.cells_card fun _ hi _ hj hij => hsep (hs hi) (hs hj) hij]
  refine ⟨?_, Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans_eq he)⟩
  calc
    _ ≤ 4*S.card * r^3 := Nat.mul_le_mul_right _ hk
    _ = S.card * (4*r^3) := by ring
    _ ≤ S.card * ((2*r+1)^3) := by
      apply Nat.mul_le_mul_left
      refine (Nat.mul_le_mul_right (r^3) (show 4 ≤ 2^3 by decide)).trans ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.le_succ _) _

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

include hf in
private theorem sum_le (F : Finset Site → Ω → ℝ) (hi : ∀ S, Integrable (F S) μ)
    (he : 0 ≤ e)
    (h : ∀ C ∈ A, ∀ S ⊆ C, k ≤ 4*S.card → (∫ σ, F S σ ∂μ) ≤ e) :
    (∫ σ, ∑ C ∈ A, ∑ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card), F S σ ∂μ) ≤
      (2 * (spreadCount:ℝ))^k * e := by
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun S _ => hi S]
  refine (Finset.sum_le_card_nsmul _ _ ((2:ℝ)^k * e) ?_).trans ?_
  · intro C hC
    rw [integral_finsetSum _ fun S _ => hi S]
    refine (Finset.sum_le_card_nsmul _ _ e ?_).trans ?_
    · intro S hS
      obtain ⟨hs,hk⟩ := Finset.mem_filter.mp hS
      exact h C hC S (Finset.mem_powerset.mp hs) hk
    · rw [nsmul_eq_mul]
      have hn : (C.powerset.filter fun S => k ≤ 4*S.card).card ≤ 2^k :=
        (Finset.card_filter_le _ _).trans_eq
          ((Finset.card_powerset C).trans (by rw [(hf.good C hC).1]))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he
  · rw [nsmul_eq_mul, ← mul_assoc, mul_comm (A.card:ℝ), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hf.count) (by positivity)) he

end

include hf in
theorem average (μ : Measure (T → Spin N)) [IsProbabilityMeasure μ]
    (hr : 1 ≤ r) (hi : Set.InjOn p (box (3*R) : Set Site)) (hy : Far x y p R)
    (hβ : 0 ≤ β) (hg : ∀ i, 0 ≤ g i) (hd : 0 ≤ δ) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (he : 0 ≤ e)
    (h : ∀ C ∈ A, ∀ S ⊆ C, k ≤ 4*S.card →
      (∫ σ, price β p (amplitude v σ) g ((cells r S).image (place x p)) m t ∂μ) ≤ e) :
    (∫ σ, Displacement.covariance (High.J β p) g (amplitude v σ) x y ∂μ) ≤
      (1 - success (β * (δ*δ)) r)^(k/4) +
        2 * μ.real {σ | ¬ Scatter.Strong v x p r k A δ σ} + (2 * (spreadCount:ℝ))^k * (2*e) := by
  let E := {σ | ¬ Scatter.Strong v x p r k A δ σ}
  have hE : MeasurableSet E := (Scatter.measurable_strong v x p r k A δ).compl
  let F (S : Finset Site) (σ : T → Spin N) :=
    2 * price β p (amplitude v σ) g ((cells r S).image (place x p)) m t
  have hF (S) : Integrable (F S) μ := (((continuous_price ..).comp
    (continuous_pi (continuous_amplitude v))).const_mul 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  let G (σ : T → Spin N) := ∑ C ∈ A, ∑ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card), F S σ
  have hG : Integrable G μ := integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun S _ => hF S
  let q := (1 - success (β * (δ*δ)) r)^(k/4)
  have hq : 0 ≤ q := pow_nonneg (sub_nonneg.mpr (success_le _ _)) _
  have hI := ((integrable_const (μ := μ) (1:ℝ)).indicator hE).const_mul 2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (((integrable_const q).add hI).add hG) (ae_of_all _ fun σ => ?_)).trans ?_
  · simp only [Pi.add_apply]
    refine (covariance hβ (fun i => (amplitude_mem v σ i).1) hg p x y).trans_le ?_
    by_cases hw : σ ∈ E
    · rw [Set.indicator_of_mem hw, mul_one]
      have hz : 0 ≤ G σ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg zero_le_two (price_pos ..)
      exact (cov_le_two ..).trans ((le_add_of_nonneg_left hq).trans (le_add_of_nonneg_right hz))
    rw [Set.indicator_of_notMem hw, mul_zero, add_zero]
    have hop : Scatter.Strong v x p r k A δ σ := not_not.mp hw
    refine (hf.cov_le hi hy hβ (fun i => (amplitude_mem v σ i).1) hg hd hop).trans
      (add_le_add le_rfl ?_)
    refine Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun S hS => ?_
    obtain ⟨hs,hk⟩ := Finset.mem_filter.mp hS
    have hn := (hf.quarter hC (Finset.mem_powerset.mp hs) hk).1
    have hp : 0 < k := hf.positive
    have hu := Finset.card_pos.mp ((by positivity : 0 < k*r^3).trans_le hn)
    exact mul_le_mul_of_nonneg_left
      (overlap_bound hβ hg (amplitude_mem v σ) p x hm ht hu) zero_le_two
  · simp only [Pi.add_apply]
    rw [integral_add (f := fun σ => q + 2 * E.indicator (fun _ => (1:ℝ)) σ)
      ((integrable_const q).add hI) hG,integral_add (integrable_const q) hI,
      integral_const,probReal_univ,one_smul,integral_const_mul,integral_indicator hE,
      setIntegral_const,smul_eq_mul,mul_one]
    refine add_le_add le_rfl (hf.sum_le F hF (mul_nonneg zero_le_two he) ?_)
    intro C hC S hs hk
    unfold F
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h C hC S hs hk) zero_le_two

end Family

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
