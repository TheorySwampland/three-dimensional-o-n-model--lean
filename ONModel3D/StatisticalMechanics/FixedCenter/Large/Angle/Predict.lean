module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Trace
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Depth
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Limit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! The predictions of the inner currents of a cube on a quotient,
uniform-phase-diagram/center/predict.md, equation (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {m d : ℕ}

/-- The current through one edge of a cube. -/
def edgeCurrent (i j : Fin N) (β : ℝ) (m : ℕ) (b : ↥(touch m)) (ω : ↥(cube m) → Spin N) : ℝ :=
  β * wedge i j (ω (left m b)) (ω (right m b))

theorem continuous_edgeCurrent (b : ↥(touch m)) : Continuous (edgeCurrent (N := N) i j β m b) :=
  continuous_const.mul ((continuous_wedge i j).comp
    (f := fun ω : ↥(cube m) → Spin N => (ω (left m b), ω (right m b)))
      ((continuous_apply _).prodMk (continuous_apply _)))

theorem continuous_predict (h : i ≠ j) {F : (↥(cube m) → Spin N) → ℝ} (hF : Continuous F) :
    Continuous (predict β h m F) := continuous_cond h _ (continuous_energy β m) hF

variable {T : Type} [AddCommGroup T] {p : Site →+ T}
  (hp : Function.Surjective p) (hm : ∀ x, p x = 0 → ∀ k, (m : ℤ) ∣ x k)
include hp hm

theorem predict_chart (h : i ≠ j) {F : (↥(cube m) → Spin N) → ℝ} (x : T) (σ : T → Spin N) :
    cond h (chart p m x ∘ site m) (exchange (chart p m x ∘ left m) (chart p m x ∘ right m)
        fun _ => β) (fun σ => F (σ ∘ chart p m x)) σ = predict β h m F (σ ∘ chart p m x) :=
  cond_comp h (site m) (chart_injective m hp hm x) (site_injective m) (energy β m) F σ

variable [Fintype T]

/-- The trace bound on a finite quotient, for edges at depth at least `d`. -/
theorem mean_predict_sq_le (h : i ≠ j) (hβ : 0 < β) (hd : 4 ≤ d) (x : T)
    (S : Finset ↥(touch m)) (hS : ∀ b ∈ S, d ≤ depth m b.val.1) :
    mean (action (N := N) β p) (fun σ => ∑ b ∈ S,
      (predict β h m (edgeCurrent i j β m b) (σ ∘ chart p m x))^2) ≤ 900 * β^2 * m^2 / d := by
  classical
  let c := d / 2 - 1
  have hc : 0 < c := by omega
  let o := residue p m x
  let x₀ : {t : T // residue p m t = o} := ⟨x, rfl⟩
  let M := blocks m hp hm o
  let δ := torusDepth p m x
  let e (b : ↥(touch m)) : T × Fin 3 := (chart p m x (left m b), b.val.2)
  have he : Function.Injective e := fun a b hab => by
    have h1 := chart_injective m hp hm x (congrArg (fun q : T × Fin 3 => q.1) hab)
    have h2 : a.val.2 = b.val.2 := congrArg (fun q : T × Fin 3 => q.2) hab
    exact Subtype.ext (Prod.ext (congrArg (fun q : ↥(cube m) => q.val) h1) h2)
  have ht (b : ↥(touch m)) : target p (e b) = chart p m x (right m b) := (chart_right m x b).symm
  have hδ (y : ↥(cube m)) : δ (chart p m x y) = depth m y.val :=
    torusDepth_chart hp hm x y.property
  have h0 (z : T) (hz : ∀ l, (chart p m x ∘ site m) l ≠ z) : δ z = 0 := by
    by_cases hy : ∃ y ∈ cube m, x + p y = z
    · obtain ⟨y, hy, rfl⟩ := hy
      rw [show δ (x + p y) = depth m y from torusDepth_chart hp hm x hy]
      exact depth_interior hy fun hi => hz ⟨y, hi⟩ rfl
    · exact torusDepth_of_notMem fun w hw hh => hy ⟨w, hw, hh⟩
  have hv {a b : ℕ} (ha : a = 0) (hb : b = 0) :
      β * (Real.pi / 2 * tent c a - Real.pi / 2 * tent c b)^2 = 0 := by
    rw [ha, hb, sub_self, sq, mul_zero, mul_zero]
  have hen : (∑ q : T × Fin 3, β * (Real.pi / 2 * tent c (δ q.1) -
      Real.pi / 2 * tent c (δ (target p q)))^2) / 2 ≤ 90 * β * m^2 / c := by
    have hz (z : {t : T // residue p m t = o}) (hzx : z ≠ x₀) :
        (∑ b : ↥(touch m), β * (Real.pi / 2 * tent c (δ (chart p m z.val (left m b))) -
          Real.pi / 2 * tent c (δ (target p (chart p m z.val (left m b), b.val.2))))^2) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hs := M.separate z x₀ hzx b
      rw [← chart_right]
      exact hv (h0 _ fun l => (hs l).1) (h0 _ fun l => (hs l).2)
    have hf (b : Outer p m o) : β * (Real.pi / 2 * tent c (δ b.val.1) -
        Real.pi / 2 * tent c (δ (target p b.val)))^2 = 0 := by
      have hs := M.frame x₀ b
      exact hv (h0 _ fun l => (hs l).1) (h0 _ fun l => (hs l).2)
    rw [sum_edges m hp hm o]
    simp only [hf, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single x₀ (fun z _ hzx => hz z hzx) fun hn => absurd (Finset.mem_univ _) hn]
    have hq (b : ↥(touch m)) : β * (Real.pi / 2 * tent c (δ (chart p m x₀.val (left m b))) -
        Real.pi / 2 * tent c (δ (target p (chart p m x₀.val (left m b), b.val.2))))^2 =
        β * (Real.pi / 2)^2 * (tent c (depth m (left m b)) - tent c (depth m (right m b)))^2 := by
      rw [← chart_right, hδ, hδ]
      ring
    simp only [hq, ← Finset.mul_sum]
    have hE := tent_energy_le (m := m) hc
    have hpi : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
    have hc' : (0:ℝ) < c := by exact_mod_cast hc
    have hk : 0 ≤ (m:ℝ)^2 / c := by positivity
    calc β * (Real.pi / 2)^2 * (∑ b, (tent c (depth m (left m b)) -
          tent c (depth m (right m b)))^2) / 2 ≤
          β * (Real.pi / 2)^2 * (72 * (m:ℝ)^2 / c) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) zero_le_two
      _ = 9 * β * (Real.pi^2 * ((m:ℝ)^2 / c)) := by ring
      _ ≤ 9 * β * (10 * ((m:ℝ)^2 / c)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpi hk) (by positivity)
      _ = 90 * β * m^2 / c := by ring
  have ha : action (N := N) β p = exchange Prod.fst (target p) fun _ => β :=
    funext fun σ => action_eq_sum β p σ
  have hmain := mean_prediction_le (N := N) (i := i) (j := j) (u := Prod.fst) (v := target p)
    (ι := chart p m x ∘ site m) (S := S.image e) (δ := δ) (c := c) h
    ((chart_injective m hp hm x).comp (site_injective m)) hβ hc
    (fun q => (torusDepth_step hp hm x q).1) (fun q => (torusDepth_step hp hm x q).2) h0
    (fun q hq => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
      rw [ht, show (e b).1 = chart p m x (left m b) from rfl, hδ, hδ]
      have h1 := hS b hb
      have h2 := depth_add b.val.2 (left_mem b) (right_mem b)
      change 2 * c + 1 ≤ depth m b.val.1 ∧ 2 * c + 1 ≤ depth m (b.val.1 + unit b.val.2)
      omega) hen (continuous_exchange (chart p m x ∘ left m) (chart p m x ∘ right m) fun _ => β)
    (by
      rw [← ha]
      exact action_steady hp hm h o x₀)
  rw [← ha] at hmain
  refine le_trans (le_of_eq (congrArg _ (funext fun σ => ?_))) (hmain.trans ?_)
  · rw [Finset.sum_image fun a _ b _ hab => he hab]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← predict_chart hp hm h x σ, ht]
    rfl
  · have hc' : (d:ℝ) ≤ 5 * c := by exact_mod_cast (by omega : d ≤ 5 * c)
    have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hc0 : (0:ℝ) < c := by exact_mod_cast hc
    rw [← mul_div_assoc, div_le_div_iff₀ hc0 hd0]
    have := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 180 * β^2 * (m:ℝ)^2)
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
