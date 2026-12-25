module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Pressure
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Merge
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Symmetry
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Tilt
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! One comparison between two rotations on a fixed section. The anisotropy of
the tilted law is read from the pressure, the exchange gives six planes, and the
six planes are merged into one, moderate.md, section 8, items 2 and 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (action prismMap uniform rate side prismGain torusGain)
open Large.Plane (localRatio familyRatio)
open Large.Charge (pairFamily)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- The anisotropy of the law tilted in one plane. -/
theorem tilt_bound (hβ : 0 ≤ β) (hij : i ≠ j) {a b : Fin N} (hab : a ≠ b) {n M : ℕ} [NeZero n]
    [NeZero M] {s t P η : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hP : Real.log (mean (action β (prismMap n M)) (fun σ : ZMod n × ZMod M × ZMod M → Spin N =>
      Real.exp (s * ∑ x, (planar i j (σ x) - 2 / N)))) ≤ P * (n * M^2))
    (hη : P + β * t^2 ≤ s * η) :
    mean (action β (prismMap n M)) (fun σ =>
      localRatio a b Prod.fst (Large.target (prismMap n M)) (fun _ => β) 0
        (fun e => t * uniform e) σ * ∑ x, (planar a b (σ x) - 2 / N)) ≤
      η * Fintype.card (ZMod n × ZMod M × ZMod M) * mean (action β (prismMap n M))
        (localRatio a b Prod.fst (Large.target (prismMap n M)) (fun _ => β) 0
          fun e => t * uniform e) := by
  let T := ZMod n × ZMod M × ZMod M
  let H : (T → Spin N) → ℝ := action β (prismMap n M)
  let r : (T → Spin N) → ℝ := localRatio a b Prod.fst (Large.target (prismMap n M))
    (fun _ => β) 0 fun e => t * uniform e
  let F : (T → Spin N) → ℝ := fun σ => ∑ x, (planar a b (σ x) - 2 / N)
  have hH : Continuous H := continuous_action _
  have hr : Continuous r := Large.Plane.continuous_localRatio _
  have hF : Continuous F := continuous_finsetSum _ fun x _ =>
    ((continuous_planar a b).comp (continuous_apply x)).sub continuous_const
  have h1 (σ) : 1 ≤ r σ := Large.Plane.one_le_localRatio (fun _ => hβ) (fun _ => le_rfl) _ σ
  have hZ : 0 ≤ mean H r := zero_le_one.trans ((LayerBridge.Capacity.mean_const hH 1).symm.trans_le
    (LayerBridge.Capacity.mean_mono hH continuous_const hr h1))
  have hL (σ) : r σ ≤ Real.exp (β * t^2 * Fintype.card T) :=
    (localRatio_le (fun _ => hβ) _ σ).trans
      (Real.exp_le_exp.mpr (contact_energy_le hβ ht ht1))
  have hsF : Continuous fun σ => s * F σ := continuous_const.mul hF
  have h2 := mean_tilt_le hH hr hsF h1 hL
  have h3 : mean H (fun σ => r σ * (s * F σ)) = s * mean H fun σ => r σ * F σ := by
    rw [← LayerBridge.Capacity.mean_const_mul]
    congr 1
    funext σ
    ring
  have hc : (Fintype.card T : ℝ) = n * M^2 := by
    simp only [T, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have h4 : Real.log (mean H fun σ => Real.exp (s * F σ)) ≤ P * (n * M^2) := by
    have h5 := mean_planar β (prismMap n M) hij hab
      fun y : T → ℝ => Real.exp (s * ∑ x, (y x - 2 / N))
    exact (congrArg Real.log h5).trans_le hP
  rw [h3, hc] at h2
  have h6 : Real.log (mean H fun σ => Real.exp (s * F σ)) + β * t^2 * (n * M^2) ≤
      s * (η * (n * M^2)) := by
    have h7 := mul_le_mul_of_nonneg_right hη (by positivity : (0:ℝ) ≤ n * M^2)
    linarith only [h4, h7]
  have h8 := h2.trans (mul_le_mul_of_nonneg_right h6 hZ)
  change mean H (fun σ => r σ * F σ) ≤ η * Fintype.card T * mean H r
  rw [hc]
  refine le_of_mul_le_mul_left (h8.trans_eq ?_) hs
  ring

/-- The exchange on a fixed section after the limit of long time. -/
theorem section_step (hβ : 0 < β) (hN : 12 ≤ N.val) (hij : i ≠ j) {C p : ℝ}
    (hC : ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (u v : E → I) (J : E → ℝ),
      (∀ e, u e ≠ v e) → (∀ e, 0 ≤ J e) →
      (∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ 6 * β) →
      ∀ (P : Large.Plane.Family N (Fin 6)) (g : E → ℝ), (∀ e, |g e| ≤ 1) →
        ∀ (j : ℕ) (t : ℝ), 0 < t → 2 ^ j * p * t ≤ 1 → ∀ η : ℝ, t ^ 2 ≤ η → η ≤ 1 →
          (∀ l, mean (exchange u v J) (fun σ =>
            localRatio (P.first l) (P.second l) u v J 0 (fun e => t * g e) σ *
              ∑ i, (planar (P.first l) (P.second l) (σ i) - 2 / N)) ≤
            η * Fintype.card I * mean (exchange u v J)
              (localRatio (P.first l) (P.second l) u v J 0 fun e => t * g e)) →
          6 * p * 4 ^ j * Large.gain u v J (P.first 0) (P.second 0) (exchange u v J)
              (fun e => t * g e) ≤
            Real.log (familyRatio P u v J (exchange u v J)
              fun _ e => 2 ^ j * p * t * g e) + C * η * Real.log (2 / η) * Fintype.card I)
    (hp : 0 < p) {s t P η : ℝ} (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1) {q : ℕ} (hq : 0 < q)
    (hP : ∀ (n M : ℕ) [NeZero n] [NeZero M], q ∣ n → q ∣ M →
      Real.log (mean (action β (prismMap n M)) (fun σ : ZMod n × ZMod M × ZMod M → Spin N =>
        Real.exp (s * ∑ x, (planar i j (σ x) - 2 / N)))) ≤ P * (n * M^2))
    (hη : P + β * t^2 ≤ s * η) (hη0 : t^2 ≤ η) (hη1 : η ≤ 1) (m : ℕ) (hw : 2^m * p * t ≤ 1)
    (M : ℕ) [NeZero M] (hM : q ∣ M) (hM2 : 2 ≤ M) :
    6 * p * 4^m * (t^2 / 2 * rate β i j M t) ≤
      (2^m * p * t)^2 / 2 * rate β i j M (2^m * p * t) + C * η * Real.log (2 / η) := by
  let w := 2^m * p * t
  have hw0 : 0 < w := by positivity
  let A := pairFamily 6 (N := N) (by omega)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := ((Large.Charge.hasRate hβ.le hij).side M ht ht1).const_mul (6 * p * 4^m * (t^2 / 2))
  have h2 : 6 * p * 4^m * (t^2 / 2 * rate β i j M t) = 6 * p * 4^m * (t^2 / 2) * rate β i j M t := by
    ring
  rw [h2]
  refine le_of_tendsto h1 ?_
  have hm2 : ∀ᶠ k in atTop, 2 ≤ side k := Large.tendsto_side.eventually (eventually_ge_atTop 2)
  filter_upwards [Large.dvd_side hq, hm2, log_familyRatio_le (r := 6) (N := N) (by omega) (by omega)
    hβ.le hij M hw0.ne' hε] with k hk hk2 hk3
  let n := side k
  let T := ZMod n × ZMod M × ZMod M
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos (side k))
  have hM0 : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hV : (0:ℝ) < n * M^2 := by positivity
  have hc : (Fintype.card T : ℝ) = n * M^2 := by
    simp only [T, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have h5 := hC T (T × Fin 3) Prod.fst (Large.target (prismMap n M)) (fun _ => β)
    (source_ne_target hk2 hM2) (fun _ => hβ.le) (degree_le hβ.le (prismMap n M)) A uniform
    abs_uniform_le m t ht hw η hη0 hη1 fun l => by
      rw [← Large.Plane.action_eq]
      exact tilt_bound hβ.le hij (A.ne l) hs ht.le ht1
        (hP n M ((Nat.dvd_mul_left q 2).trans hk) hM) hη
  rw [← Large.Plane.action_eq, hc] at h5
  have h6 : Large.gain Prod.fst (Large.target (prismMap n M)) (fun _ => β) (A.first 0) (A.second 0)
      (action β (prismMap n M)) (fun e => t * uniform e) =
        t^2 / 2 * (n * M^2) * prismGain β i j n M t := by
    have h7 := torusGain_plane β (prismMap n M) hij (A.ne 0) fun e => t * uniform e
    have h8 : prismGain β i j n M t = 2 * torusGain β (prismMap n M) i j (fun e => t * uniform e) /
        (t^2 * (n * M^2)) := rfl
    rw [h8, ← h7]
    change torusGain β (prismMap n M) (A.first 0) (A.second 0) _ = _
    have hn1 := hn0.ne'
    field_simp
  rw [h6] at h5
  have h9 := h5.trans (add_le_add_left hk3 _)
  refine le_of_mul_le_mul_right ?_ hV
  change 6 * p * 4^m * (t^2 / 2) * prismGain β i j n M t * (n * M^2) ≤
    (w^2 / 2 * rate β i j M w + C * η * Real.log (2 / η) + ε) * (n * M^2)
  linarith only [h9]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
end
