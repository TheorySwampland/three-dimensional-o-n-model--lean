module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Cost
import Mathlib.Tactic.Positivity

/-! Transfer actual velocity detection to the corrected columns.
The moving coordinate can have a different linear part at each step.
Its inverse bound is uniform on the visit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter Asymptotics Meet
open scoped Topology

theorem Speed.Envelope.next_cost {H : ℝ → ℝ} {ℓ β : ℝ} (h : Speed.Envelope H ℓ)
    (s₀ : ℝ) (hℓ : 0 < ℓ) (hβ : 0 < β) :
    (fun i => Speed.cost H β s₀ ℓ (i+1)) =O[atTop] Speed.cost H β s₀ ℓ := by
  obtain ⟨K, hK, hcomp⟩ := h.compare
  have ht := Speed.tendsto_time s₀ hℓ
  apply IsBigO.of_bound K
  filter_upwards [ht.eventually hcomp, ht.eventually_ge_atTop 0] with i hi hi'
  rw [Real.norm_of_nonneg (h.cost_nonneg _ _ _), Real.norm_of_nonneg (h.cost_nonneg _ _ _),
    Speed.cost, Speed.cost, Speed.time_succ, mul_add]
  have hstep := le_add_of_nonneg_right (a := Speed.time s₀ ℓ i) hℓ.le
  exact add_le_add (hi _ ⟨hstep, le_rfl⟩).2 ((Speed.error_antitone hβ hi'
    (hi'.trans hstep) hstep).trans (le_mul_of_one_le_left (Speed.error_pos _ _).le hK))

namespace Path

variable {E A V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℕ} {x : ℕ → E} {w ε : ℕ → ℝ} {z : ℕ → A} {v : ℕ → V} {R : V →ₗ[ℝ] A}
    {φ : ℕ → FormalMultilinearSeries ℝ A E} {k : ℕ}

omit [NormedSpace ℝ E] in
private theorem sum_bound {u : ℕ → E} {y : ℕ → ℝ}
    (h₂ : (fun i => y i ^ 2) =O[l] fun i => w i ^ 2) :
    scale u y 2 =O[l] scale u w 2 := by
  have hleft : (fun i => ‖u i‖) =O[l] scale u w 2 :=
    IsBigO.of_norm_le fun i => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hright : (fun i => w i ^ 2) =O[l] scale u w 2 :=
    IsBigO.of_norm_le fun i => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_left (norm_nonneg _)
  exact hleft.add (h₂.trans hright)

/-- A Taylor formula in the raw displacement with a quadratic error
at the two speeds gives both one-step comparison inequalities. -/
theorem column_transfer {W : ℕ → ℝ} (hp : BoundedCoeff l φ) (h₀ : ∀ i, φ i 0 = 0)
    (hj : LowerBound l φ) (hk : 1 ≤ k) (hs : Small l z W) (hW : W =O[l] w)
    (he : (fun i => jet φ k z i - (x (i+1) - x i)) =O[l] error z W k 2) :
    ∃ K > (0 : ℝ), ∀ᶠ i in l,
      ‖x (i+1) - x i‖ ≤ K * ‖z i‖ + K * w i ^ 2 ∧
      ‖z i‖ ≤ K * ‖x (i+1) - x i‖ + K * w i ^ 2 := by
  let u (i : ℕ) := x (i+1) - x i
  have h₁ : z =O[l] scale u w 2 :=
    (hj.inverse (v := u) hp h₀ hs hk he).trans (sum_bound (hW.pow 2))
  have hzero (i : ℕ) : jet φ 0 z i = 0 := by
    simp only [jet_eq_sum, Nat.zero_add, Finset.sum_range_one, term, h₀, zero_apply]
  have ht : jet φ k z =O[l] fun i => ‖z i‖ ^ (0+1) := by
    simpa only [hzero, sub_zero] using hp.tail hs.displacement (Nat.zero_le k)
  have hb : error z W k 2 =O[l] error z W 0 2 :=
    ((norm_power hs.displacement (Nat.succ_le_succ (Nat.zero_le k))).trans
      (hs.power 0 2)).add (hs.speed_power 0 2)
  have hd : u =O[l] error z W 0 2 := (he.trans hb).congr_of_sub.mp (ht.trans (hs.power 0 2))
  have h₂ : u =O[l] scale z w 2 := by
    have ha : u =O[l] scale z W 2 := by
      refine hd.congr_right fun i => ?_
      simp [scale, error]
    exact ha.trans (sum_bound (hW.pow 2))
  obtain ⟨B, hB, hB'⟩ := h₁.exists_pos
  obtain ⟨C, hC, hC'⟩ := h₂.exists_pos
  refine ⟨max C B, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hB'.bound, hC'.bound] with i hi hi'
  rw [scale, Real.norm_of_nonneg (by positivity)] at hi hi'
  rw [← mul_add, ← mul_add]
  exact ⟨hi'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem Column.of_jet (hx : Tendsto x l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (hn : ∀ i, 0 ≤ w i) (hnext : (fun i => w (i+1)) =O[l] w)
    (hR : Function.Injective R) (hu : z =O[l] w)
    (hv : ∃ c > (0 : ℝ), ∀ᶠ i in l, 2 * ε i ≤ w i → c * w i ≤ ‖v i‖)
    (hr : ∀ η > (0 : ℝ), ∀ᶠ i in l, 2 * ε i ≤ w i → ‖z i - R (v i)‖ ≤ η * w i)
    (hp : BoundedCoeff l φ) (h₀ : ∀ i, φ i 0 = 0) (hj : LowerBound l φ) (hk : 1 ≤ k)
    (he : (fun i => jet φ k z i - (x (i+1) - x i)) =O[l]
      error z (fun i => w i + w (i+1)) k 2) : Column l x w ε z v R := by
  have hW := (isBigO_refl w l).add hnext
  have hs : Small l z (fun i => w i + w (i+1)) :=
    ⟨hu.trans_tendsto hw, hW.trans_tendsto hw,
      Eventually.of_forall fun _ => add_nonneg (hn _) (hn _)⟩
  obtain ⟨B, hB, hb⟩ := hu.exists_pos
  refine ⟨hx, hR, ⟨B, hB.le, ?_⟩, hv, hr, column_transfer hp h₀ hj hk hs hW he⟩
  filter_upwards [hb.bound] with i hi
  rwa [Real.norm_of_nonneg (hn i)] at hi

end Path
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
