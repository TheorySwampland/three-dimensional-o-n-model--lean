module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Ray
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound

/-! A weighted cluster of separated observations has a bounded
prediction at one enclosing radius. This permits all previously
inserted shells to be grouped into the spectator of the outer
stress integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Construction.Transfer (group_bounded)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Gap.Infinity (Priced product_price)
open Stress.Fixed (prediction_smul prediction_finsetSum_le)
variable {k t r : ℕ} {Y Z : Observable} {M R y : ℝ}

def Word.Inside (w : Word k t Y Z) (r : ℕ) : Prop :=
  ∀ i, move (w.center i) (box (4 * w.radius i)) ⊆ box (r - 1)

theorem Word.Inside.support {w : Word k t Y Z} (h : w.Inside r) :
    DependsOn (boxWord w.center w.read) (box r : Set Site) := by
  intro σ τ he
  refine Finset.prod_congr rfl fun i _ => w.localize i fun x hx => he (w.center i + x) ?_
  exact Critical.Cut.box_subset (Nat.sub_le _ _) (h i ((mem_move _ x).mpr
    (Critical.Cut.box_subset (by omega) hx)))

theorem priced_sum (ht : Current.BoundedTwist) {u : ℕ → ℕ}
    (hn : Tendsto u atTop atTop) (hR : 0 < R) (hm : 0 < M) (hy : 0 < y)
    {X : ℕ → Observable}
    (h : ∀ᶠ j in atTop, ∃ (p t : ℕ) (F G : Observable)
        (b : Fin p → ℝ) (w : Fin p → Word k t F G),
      prediction F t ≤ 1 ∧ (∑ i, |b i|) ≤ M ∧
      (∀ i, (w i).Controlled M d y ∧ (w i).Inside ⌊R * u j⌋₊) ∧
      X j = ∑ i, b i • boxWord (w i).center (w i).read) :
    Priced u X := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  let U := C ^ (k+2) * (M * y ^ (-d) * M ^ k)
  have hu : 0 < U := by unfold U; positivity
  refine ⟨R,M*U,hR,mul_pos hm hu,?_⟩
  filter_upwards [h,((tendsto_nat_floor_mul_atTop _ hR).comp hn).eventually
    (eventually_gt_atTop 0)] with j hj hr
  obtain ⟨p,t,F,G,b,w,hF,hb,hw,he⟩ := hj
  let T (i : Fin p) := b i • boxWord (w i).center (w i).read
  have hf (i : Fin p) : IsBoundedObservable (T i) :=
    (group_bounded (w i).finite (w i).center Finset.univ).smul (b i)
  rw [he]
  refine ⟨.finsetSum T hf _,?_,(prediction_finsetSum_le _ T hf _).trans ?_⟩
  · intro σ τ ha
    rw [Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (b i * ·) ((hw i).2.support ha)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hu.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold T
    rw [prediction_smul]
    have hh := product_price (w i).apart (fun e => lt_of_lt_of_le (by decide : 0 < 2)
      ((w i).steps e)) hr (hw i).2 hC (fun e => hc _ ((w i).steps e))
      (w i).finite (w i).localize
    exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
      ((w i).price hF (hw i).1 hm hy) (pow_nonneg hC.le _))) (abs_nonneg _)

theorem Integrals.of_balance [l.NeBot] [m.NeBot] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {q : Fin 3} {a : κ → ℝ} {Y : κ → ι → Wall.Observable} {n : ℕ} {r : ℝ}
    (ht : Current.BoundedTwist) (hm : 0 < M) (hr : r < R)
    (h : ∀ s : ℝ, 0 < s → ∀ A : ι → Observable, Probe l N s A →
      ∃ K : ℕ → ℝ → ℝ,
        Balance (scaled s d (mixed l m A (translated q N a d Y))) K d r n ∧
        ∀ k : ℕ, 0 < k → k ≤ n + 1 → ∀ y : ℝ, R ≤ y →
          ∃ (μ : Measure (Ω k)) (g W : Ω k → ℝ), Integrable g μ ∧ (∫ x, |g x| ∂μ) ≤ M ∧
            K k y = (∫ x, g x * W x ∂μ) ∧
            ∀ᵐ x ∂μ, Element l m N (translated q N a d Y) (position q N) A s d M y k (W x)) :
    Integrals l m N q a Y d R M n := by
  intro s hs A hA k hk hk' y hy
  obtain ⟨K,hK,hf⟩ := h s hs A hA
  obtain ⟨μ,g,W,hg,hg',he,hw⟩ := hf k hk hk' y hy
  exact hK.insertion ht hk' (hr.trans_le hy) hm hg hg' he hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
