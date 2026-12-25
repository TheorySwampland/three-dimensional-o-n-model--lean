module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Family
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The rotations of six orthogonal planes at a large multiple of a table. Start
from the law tilted in the first plane, pass to the laws tilted in the other
planes, and replace the few bad sites by fresh values,
research/critical-state/work/moderate.md, section 7.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange splice)
open Large.Plane
open LayerBridge.Capacity (mean_add mean_mono mean_const_mul mean_const continuous_exchange)
open scoped ComplexConjugate

variable {N : ℕ+}

theorem exchangeBound_of_transfer {D : ℝ} (hD0 : 0 ≤ D) (hT : Transfer N D 1) :
    ExchangeBound N D := by
  intro p hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨q,hq1,hqq⟩ : ∃ q : ℝ, 1 < q ∧ q * q = p :=
    ⟨√p,by rw [Real.lt_sqrt zero_le_one]; simpa using hp,Real.mul_self_sqrt hp0.le⟩
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq1).le
  obtain ⟨K,hK,T⟩ := hT
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast N.pos
  let r : ℝ := 1 / (2 * N)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hN1])
  let c := min r K⁻¹
  have hc0 : 0 < c := lt_min hr0 (inv_pos.mpr hK0)
  have hcr : c ≤ r := min_le_left _ _
  have hcK : c * K ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hK0.le).trans_eq
    (inv_mul_cancel₀ hK0.ne')
  obtain ⟨C₂,hC₂,h2⟩ := gain_stable D hq1 hc0 (hcr.trans hr1)
  obtain ⟨C₁,hC₁,h1⟩ := gain_stable D (hqq.symm ▸ hp : 1 < q * q) hc0 (hcr.trans hr1)
  let A := q * C₂
  have hA : 0 ≤ A := mul_nonneg hq0 hC₂
  let B := C₁ + 6 * C₂ + 2 * D - Real.log (room N)
  have hB : 0 ≤ B := by
    have h := Real.log_nonpos (room_pos N).le (room_le_one N)
    simp only [B]
    linarith only [h, hC₁, hC₂, hD0]
  refine ⟨20 * A + 2 + 5 * D * (2 * (A + B) + 1) + 1,by positivity,?_⟩
  intro I E _ _ _ u v J huv hJ hD P g hg j t ht htp η hη hη1 hyp
  have hη0 : 0 < η := (pow_pos ht 2).trans_le hη
  let n : ℝ := Fintype.card I
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let ℓ := Real.log (2 / η)
  have hℓ : 1 / 2 ≤ ℓ := by
    have h := Real.log_le_log zero_lt_two (le_div_self zero_le_two hη0 hη1)
    have h' := Real.log_two_gt_d9
    exact (by linarith only [h'] : (1:ℝ)/2 ≤ Real.log 2).trans h
  let ε := η / 2
  have hε : 0 < ε := half_pos hη0
  have hε1 : ε < 1 := by simp only [ε]; linarith only [hη1]
  have hlε : Real.log ε = -ℓ := by
    simp only [ε, ℓ]
    rw [← Real.log_inv, inv_div]
  let Λ := B + ℓ
  have hΛ0 : 0 ≤ Λ := by simp only [Λ]; linarith only [hB, hℓ]
  have hΛ : Λ = C₁ + Fintype.card (Fin 6) * C₂ + 2 * D - Real.log (room N) - Real.log ε := by
    rw [hlε, Fintype.card_fin]
    simp only [Λ, B]
    push_cast
    ring
  let s (e : E) := t * g e
  have hq4 : 1 ≤ p * 4 ^ j := one_le_mul_of_one_le_of_one_le hp.le (one_le_pow₀ (by norm_num))
  have ht1 : t ≤ 1 := by
    have h : 1 ≤ 2 ^ j * p := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hp.le
    exact (le_mul_of_one_le_left ht.le h).trans htp
  have hs (e) : |s e| ≤ t := by
    simp only [s]
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le (hg e)
  let H : (I → Spin N) → ℝ := exchange u v J
  have hH : Continuous H := continuous_exchange u v J N
  let ρ (l : Fin 6) : (I → Spin N) → ℝ := localRatio (P.first l) (P.second l) u v J 0 s
  have hρ (l) : Continuous (ρ l) := continuous_localRatio s
  have hρ1 (l σ) : 1 ≤ ρ l σ := one_le_localRatio hJ (fun _ => le_rfl) s σ
  have hρ0 (l σ) : 0 < ρ l σ := zero_lt_one.trans_le (hρ1 l σ)
  have hρl (l σ) : Real.log (ρ l σ) = tableGain u v J s (radii P l σ) := by
    simp only [ρ]
    rw [localRatio_eq (P.ne l)]
    rfl
  let Z := mean H (ρ 0)
  have hZl (l) : mean H (ρ l) = Z := by
    have h := mean_plane (u := u) (v := v) (J := J) (I := I) (P.ne l) (P.ne 0) (tableRatio u v J s)
    simp only [Z, ρ, funext fun σ : I → Spin N => localRatio_eq (u := u) (v := v) (J := J) (P.ne l) s σ,
      funext fun σ : I → Spin N => localRatio_eq (u := u) (v := v) (J := J) (P.ne 0) s σ]
    exact h
  have hZ1 : 1 ≤ Z := (mean_const hH 1).symm.trans_le
    (mean_mono hH continuous_const (hρ 0) (hρ1 0))
  have hZ : 0 < Z := zero_lt_one.trans_le hZ1
  have hZL : 0 ≤ Z * Real.log Z := mul_nonneg hZ.le (Real.log_nonneg hZ1)
  have hlc (l) : Continuous fun σ => ρ l σ * Real.log (ρ l σ) :=
    (hρ l).mul ((hρ l).log fun σ => (hρ0 l σ).ne')
  let ent (l : Fin 6) := mean H fun σ => ρ l σ * Real.log (ρ l σ)
  have e1 (l) : Z * Real.log Z ≤ ent l := by
    have h := variation hH (hρ l) (continuous_const (y := (1:ℝ))) (hρ0 l) (fun _ => one_pos)
      ((hZl l).symm ▸ hZ) ((mean_const hH 1).symm ▸ one_pos)
    rw [mean_const hH, Real.log_one, mul_zero, hZl] at h
    have h3 : (mean H fun σ => ρ l σ * (0 - Real.log (ρ l σ))) = -ent l := by
      rw [← LayerBridge.Capacity.mean_neg]
      exact congrArg _ (funext fun σ => by ring)
    rw [h3] at h
    linarith only [h]
  have e2 (l) : ent l ≤ D * t^2 * n * Z := by
    rw [← hZl l, ← mean_const_mul]
    refine mean_mono hH (hlc l) (continuous_const.mul (hρ l)) fun σ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hρ0 l σ).le
    rw [hρl]
    exact tableGain_le hJ hD ht1 hs fun i => (radii_mem P l σ i).2
  let X (l k : Fin 6) := mean H fun σ => ρ k σ * ∑ i, radii P l σ i
  have hrc (l : Fin 6) : Continuous fun σ : I → Spin N => ∑ i, radii P l σ i :=
    continuous_finsetSum _ fun i _ => continuous_planar i
  have x1 (l) : X l l ≤ (2 / N + η) * n * Z := by
    have h := hyp l
    have h3 : (mean H fun σ => ρ l σ * ∑ i, (planar (P.first l) (P.second l) (σ i) - 2 / N)) =
        X l l - 2 / N * n * Z := by
      have k1 : Continuous fun σ => ρ l σ * ∑ i, radii P l σ i := (hρ l).mul (hrc l)
      have k2 : Continuous fun σ => 2 / N * n * ρ l σ := continuous_const.mul (hρ l)
      rw [← hZl l, ← mean_const_mul, ← LayerBridge.Capacity.mean_sub H k1 k2 hH]
      refine congrArg _ (funext fun σ => ?_)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, radii, n]
      ring
    change (mean H fun σ => ρ l σ * ∑ i, (planar (P.first l) (P.second l) (σ i) - 2 / N)) ≤
      η * n * mean H (ρ l) at h
    rw [h3, hZl] at h
    linarith only [h]
  have x2 (l) (hl : l ≠ 0) : (2 / N - η) * n * Z ≤ X l 0 := by
    obtain ⟨d1,d2,d3,d4⟩ := P.separate 0 l hl.symm
    exact outer_le (P.ne 0) (P.ne l) d1 d2 d3 d4 s hη0.le hZ.le (hyp 0)
  let Φ (l : Fin 6) (σ : I → Spin N) := price u v J q A Λ r (fun e => 2 ^ j * s e) (radii P l σ)
  have hΦ (l) : Continuous (Φ l) := (continuous_price hJ _ _ _ _ _).comp (continuous_radii P l)
  have hst := h2 I E u v J huv hJ hD
  have tr (l) (hl : l ≠ 0) : p * 4 ^ j * ent l - A * X l l ≤
      (mean H fun σ => ρ 0 σ * Φ l σ) + (A + Λ) * (ent l - Z * Real.log Z) := by
    obtain ⟨d1,d2,d3,d4⟩ := P.separate l 0 hl
    have h := T I E u v J huv hJ hD (P.first l) (P.second l) (P.first 0) (P.second 0) (P.ne l)
      (P.ne 0) d1 d2 d3 d4 s (A + Λ) (add_nonneg hA hΛ0)
      (price u v J q A Λ r fun e => 2 ^ j * s e)
      (fun y => q * q * 4 ^ j * tableGain u v J s y - A * ∑ i, y i)
      (continuous_price hJ _ _ _ _ _).continuousOn
      ((continuous_const.mul (continuous_tableGain hJ s)).sub (continuous_const.mul
        (continuous_finsetSum _ fun i _ => continuous_apply i))).continuousOn
      fun x y hx hxy hy => le_price hJ hq0 hC₂ hr0.le hr1 hc0.le hcr hcK hst j s hx hxy hy
    change (mean H fun σ => ρ l σ * (q * q * 4 ^ j * tableGain u v J s (radii P l σ) -
      A * ∑ i, radii P l σ i)) ≤ (mean H fun σ => ρ 0 σ * Φ l σ) + (A + Λ) * 1 *
        (ent l - mean H (ρ l) * Real.log (mean H (ρ l))) at h
    rw [hZl, mul_one] at h
    refine le_of_eq_of_le ?_ h
    have k1 : Continuous fun σ => p * 4 ^ j * (ρ l σ * Real.log (ρ l σ)) :=
      continuous_const.mul (hlc l)
    have k2 : Continuous fun σ => A * (ρ l σ * ∑ i, radii P l σ i) :=
      continuous_const.mul ((hρ l).mul (hrc l))
    simp only [ent, X]
    rw [← mean_const_mul, ← mean_const_mul, ← LayerBridge.Capacity.mean_sub H k1 k2 hH]
    refine congrArg _ (funext fun σ => ?_)
    rw [hρl, hqq]
    ring
  let F (σ : I → Spin N) := Real.exp (rise u v J P (fun e => q * q * (2 ^ j * s e)) σ)
  have hF : Continuous F := (continuous_rise hJ P _).rexp
  let Θ := trial D ε F
  have hΘ : Continuous Θ := continuous_trial hF D ε
  have hbase : 0 < ε * Real.exp (-(2 * D)) * room N :=
    mul_pos (mul_pos hε (Real.exp_pos _)) (room_pos N)
  have hΘ0 (σ) : 0 < Θ σ := by
    have h := le_trial (D := D) hε.le hε1.le hF (fun σ => (Real.exp_pos _).le) ∅ σ
      (Real.exp_pos (rise u v J P (fun e => q * q * (2 ^ j * s e)) σ)).le fun y _ => by
        have h3 : splice ∅ σ y = σ := funext fun i => by simp [splice]
        rw [h3]
    refine lt_of_lt_of_le ?_ h
    exact mul_pos (mul_pos (pow_pos hbase _) (pow_pos (sub_pos.mpr hε1) _)) (Real.exp_pos _)
  have pos_mean {G : (I → Spin N) → ℝ} (hG : Continuous G) (h0 : ∀ σ, 0 < G σ) :
      0 < mean H G := by
    refine div_pos ?_ (LeeYang.partition_pos hH)
    have h := integral_exp_pos (μ := prior I N) (f := fun σ => Real.log (G σ) + H σ)
      ((((hG.log fun σ => (h0 σ).ne').add hH).rexp).integrable_of_hasCompactSupport
        (.of_compactSpace _))
    simpa only [Real.exp_add, Real.exp_log (h0 _)] using h
  have hmΘ := pos_mean hΘ hΘ0
  have hmF := pos_mean hF fun σ => Real.exp_pos _
  have v1 := variation hH (hρ 0) hΘ (hρ0 0) hΘ0 hZ hmΘ
  have v2 : Z * Real.log (mean H Θ) ≤ Z * Real.log (mean H F) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hmΘ (mean_trial_le hJ hD hε.le hε1.le hF
      fun σ => (Real.exp_pos _).le)) hZ.le
  have low : (p * 4 ^ j - 1) * ent 0 + ∑ l ∈ Finset.univ.erase (0 : Fin 6),
      ((mean H fun σ => ρ 0 σ * Φ l σ) + A * X l 0) + n * Real.log (1-ε) * Z ≤
        mean H fun σ => ρ 0 σ * (Real.log (Θ σ) - Real.log (ρ 0 σ)) := by
    have k1 : Continuous fun σ => (p * 4 ^ j - 1) * (ρ 0 σ * Real.log (ρ 0 σ)) :=
      continuous_const.mul (hlc 0)
    have k2 (l : Fin 6) : Continuous fun σ => ρ 0 σ * Φ l σ := (hρ 0).mul (hΦ l)
    have k3 (l : Fin 6) : Continuous fun σ => A * (ρ 0 σ * ∑ i, radii P l σ i) :=
      continuous_const.mul ((hρ 0).mul (hrc l))
    have k4 (l : Fin 6) : Continuous fun σ => ρ 0 σ * Φ l σ + A * (ρ 0 σ * ∑ i, radii P l σ i) :=
      (k2 l).add (k3 l)
    have k5 : Continuous fun σ => ∑ l ∈ Finset.univ.erase (0 : Fin 6),
        (ρ 0 σ * Φ l σ + A * (ρ 0 σ * ∑ i, radii P l σ i)) :=
      continuous_finsetSum _ fun l _ => k4 l
    have k6 : Continuous fun σ => n * Real.log (1-ε) * ρ 0 σ := continuous_const.mul (hρ 0)
    have k7 : Continuous fun σ => (p * 4 ^ j - 1) * (ρ 0 σ * Real.log (ρ 0 σ)) +
        ∑ l ∈ Finset.univ.erase (0 : Fin 6),
          (ρ 0 σ * Φ l σ + A * (ρ 0 σ * ∑ i, radii P l σ i)) := k1.add k5
    have he : (p * 4 ^ j - 1) * ent 0 + ∑ l ∈ Finset.univ.erase (0 : Fin 6),
        ((mean H fun σ => ρ 0 σ * Φ l σ) + A * X l 0) + n * Real.log (1-ε) * Z =
          mean H fun σ => (p * 4 ^ j - 1) * (ρ 0 σ * Real.log (ρ 0 σ)) +
            ∑ l ∈ Finset.univ.erase (0 : Fin 6),
              (ρ 0 σ * Φ l σ + A * (ρ 0 σ * ∑ i, radii P l σ i)) + n * Real.log (1-ε) * ρ 0 σ := by
      rw [mean_add H k7 k6 hH, mean_add H k1 k5 hH, mean_sum hH _ k4, mean_const_mul,
        mean_const_mul]
      refine congrArg (· + _) (congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => ?_))
      rw [mean_add H (k2 l) (k3 l) hH, mean_const_mul]
    rw [he]
    refine mean_mono hH (k7.add k6) ((hρ 0).mul ((hΘ.log fun σ => (hΘ0 σ).ne').sub
      ((hρ 0).log fun σ => (hρ0 0 σ).ne'))) fun σ => ?_
    have h := le_log_trial hJ hC₂ hC₁ hr0.le hr1 hc0.le hcr le_rfl hst
      (h1 I E u v J huv hJ hD) P 0 j s (A := A) hε hε1 hΛ hΛ0 σ
    have h3 := mul_le_mul_of_nonneg_left h (hρ0 0 σ).le
    rw [← hρl] at h3
    have h4 : ∑ l ∈ Finset.univ.erase (0 : Fin 6),
        (ρ 0 σ * Φ l σ + A * (ρ 0 σ * ∑ i, radii P l σ i)) = ρ 0 σ *
          ∑ l ∈ Finset.univ.erase (0 : Fin 6), (price u v J q A Λ r (fun e => 2 ^ j * s e)
            (radii P l σ) + A * ∑ i, radii P l σ i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h4]
    change _ ≤ ρ 0 σ * (Real.log (trial D ε F σ) - Real.log (ρ 0 σ))
    refine le_trans (le_of_eq ?_) (le_trans (sub_le_sub_right h3 (ρ 0 σ * Real.log (ρ 0 σ)))
      (le_of_eq (by rw [mul_sub])))
    rw [← hqq]
    simp only [n]
    ring
  have b1 (l) (hl : l ∈ Finset.univ.erase (0 : Fin 6)) : p * 4 ^ j * (Z * Real.log Z) -
      2 * A * η * n * Z - (A + Λ) * (D * t^2 * n * Z) ≤
        (mean H fun σ => ρ 0 σ * Φ l σ) + A * X l 0 := by
    have hl0 := Finset.ne_of_mem_erase hl
    have h3 := tr l hl0
    have h4 := mul_le_mul_of_nonneg_left (e1 l) (zero_le_one.trans hq4)
    have h5 := mul_le_mul_of_nonneg_left (x1 l) hA
    have h6 := mul_le_mul_of_nonneg_left (x2 l hl0) hA
    have h7 := mul_le_mul_of_nonneg_left (e2 l) (add_nonneg hA hΛ0)
    have h8 := mul_nonneg (add_nonneg hA hΛ0) hZL
    linarith only [h3, h4, h5, h6, h7, h8]
  have b2 := Finset.card_nsmul_le_sum _ _ _ b1
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at b2
  have b3 := mul_le_mul_of_nonneg_left (e1 0) (sub_nonneg.mpr hq4)
  have b4 : -η ≤ Real.log (1-ε) := by
    have h := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hε1)
    refine le_trans ?_ h
    have h3 : (1-ε)⁻¹ ≤ 1 + η := by
      rw [inv_le_comm₀ (sub_pos.mpr hε1) (by linarith only [hη0]), inv_le_iff_one_le_mul₀
        (by linarith only [hη0])]
      simp only [ε]
      nlinarith only [hη0, hη1]
    linarith only [h3]
  have b5 := mul_le_mul_of_nonneg_left b4 (mul_nonneg hn hZ.le)
  have total : Z * (6 * p * 4 ^ j * Real.log Z) ≤ Z * (Real.log (mean H F) +
      (10 * A * η * n + 5 * (A + Λ) * (D * t^2 * n) + η * n)) := by
    have h5 : ((6 - 1 : ℕ) : ℝ) = 5 := by norm_num
    rw [h5] at b2
    linarith only [low, v1, v2, b2, b3, b5]
  have total := le_of_mul_le_mul_left total hZ
  have hF' : familyRatio P u v J H (fun _ e => 2 ^ j * p * t * g e) = mean H F := by
    have h3 : (fun e => 2 ^ j * p * t * g e) = fun e => q * q * (2 ^ j * s e) := by
      funext e
      rw [hqq]
      simp only [s]
      ring
    change familyRatio P u v J H (fun _ => fun e => 2 ^ j * p * t * g e) = _
    rw [h3]
    exact familyRatio_rise hJ P _
  rw [gain_eq (P.ne 0) hJ]
  change 6 * p * 4 ^ j * Real.log Z ≤ Real.log (familyRatio P u v J H _) + _ * η * ℓ * n
  rw [hF']
  refine total.trans (add_le_add_right ?_ _)
  have hηn : 0 ≤ η * n := mul_nonneg hη0.le hn
  have a1 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hA hηn)
  have a2 := mul_le_mul_of_nonneg_left hℓ hηn
  have a3 : (A + Λ) * (D * t^2 * n) ≤ (2 * (A + B) + 1) * ℓ * (D * (η * n)) := by
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · have h := mul_le_mul_of_nonneg_left hℓ (add_nonneg hA hB)
      simp only [Λ]
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη hn) hD0
      linarith only [h]
  have a4 : 0 ≤ η * ℓ * n := by positivity
  linarith only [a1, a2, a3, a4]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
