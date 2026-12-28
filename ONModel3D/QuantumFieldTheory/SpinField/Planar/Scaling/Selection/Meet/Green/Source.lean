module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Update
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Depth
import Mathlib.Tactic.Abel

/-! Subtract the real and polynomial updates in the original
coordinates, extracting the linearized equation and its source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {a d : ι → ℝ} {y : ι → E} {x v : ι → F} {u : ι → G}
    {p : ι → FormalMultilinearSeries ℝ E F} {q : ι → FormalMultilinearSeries ℝ F G}
    {w : ι → FormalMultilinearSeries ℝ E G} {m n : ℕ}

theorem linear (q : ι → FormalMultilinearSeries ℝ F G) (x v : ι → F) (s : ι) :
    jet q 1 x s - jet q 1 v s = q s 1 (fun _ => x s - v s) := by
  have h₀ : term q 0 x s = term q 0 v s := congrArg (q s 0)
    (Subsingleton.elim (fun _ => x s) (fun _ => v s))
  simp only [jet_eq_sum, sum_range_succ, range_zero, sum_empty, zero_add, h₀,
    add_sub_add_left_eq_sub]
  have h := ((q s 1).map_update_sub (fun _ => x s) 0 (x s) (v s)).symm
  simp only [Function.update_eq_const_of_subsingleton] at h
  exact h

/-- Source in the equation obtained after subtracting the formal
trajectory and retaining the first variation of the real update. -/
def residual (q : ι → FormalMultilinearSeries ℝ F G) (x : ι → F) (u : ι → G)
    (p : ι → FormalMultilinearSeries ℝ E F) (w : ι → FormalMultilinearSeries ℝ E G)
    (m : ℕ) (y : ι → E) (s : ι) :=
  (u s - jet w m y s) - q s 1 (fun _ => x s - jet p m y s)

/-- The nonlinear source gains three quarters of a power on the old
error. The remaining terms have at least half a power beyond the final
order. The real update and formal window end errors are distinct. -/
theorem source (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hp : Controlled l a p) (hq : Controlled l a q) (h₀ : ∀ s, p s 0 = 0)
    (hx : Input l a x) (hm : 1 ≤ m) (hn : m ≤ n)
    (hd : (fun s => x s - jet p m y s) =O[l] d)
    (hu : (fun s => u s - jet q n x s) =O[l] rate a (m+1/2))
    (hw : ∀ i ∈ range (m+1), (fun s => (q s).comp (p s) i - w s i) =O[l] rate a (m+1/2)) :
    residual q x u p w m y =O[l] fun s =>
      rate a (3/4) s * ‖d s‖ + rate a (m+1/2) s := by
  have ht : Tendsto y l (𝓝 0) := (IsBigO.of_norm_eventuallyLE hy).trans_tendsto ha.zero
  have hr := ((hx.lower hq ha hn hu).add (hp.compose hq ha hy h₀ m)).add
    (jet_of_coeff (p := fun s => (q s).comp (p s)) (q := w) ht hw)
  have hv := (hq.lipschitz ha hx.small (hp.small ha hy h₀ m) m).trans
    ((isBigO_refl (rate a (3/4)) l).mul hd.norm_left.norm_right)
  let D (s : ι) := rate a (3/4) s * ‖d s‖ + rate a (m+1/2) s
  have h₁ : rate a (m+1/2) =O[l] D := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards with s
    rw [Real.norm_of_nonneg (rate_pos _ _ _).le]
    exact le_add_of_nonneg_left (mul_nonneg (rate_pos _ _ _).le (norm_nonneg _))
  have h₂ : (fun s => rate a (3/4) s * ‖d s‖) =O[l] D := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards with s
    rw [Real.norm_of_nonneg (mul_nonneg (rate_pos _ _ _).le (norm_nonneg _))]
    exact le_add_of_nonneg_right (rate_pos _ _ _).le
  refine ((hr.trans h₁).add (hv.trans h₂)).congr_left fun s => ?_
  rw [residual, ← linear q x (jet p m y), nonlinear_eq q hm, nonlinear_eq q hm]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
