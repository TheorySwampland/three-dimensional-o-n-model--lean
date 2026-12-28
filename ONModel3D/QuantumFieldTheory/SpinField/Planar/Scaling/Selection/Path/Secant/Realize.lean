module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Cutoff

/-! Agreement with arbitrarily accurate finite truncations of a moving
series. First fix the degree and the accuracy, then take a finite cutoff,
then pass to late visits. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {l : Filter ι} {w : ι → ℝ}
    {p : ℕ → Family ι E F} {A B : Family ι E F}

def Represents (l : Filter ι) (w : ι → ℝ) (A : Family ι E F) (p : ℕ → Family ι E F) : Prop :=
  ∀ k N : ℕ, ∀ᶠ m in atTop,
    (fun z : ι × E => A z.1 k (fun _ => z.2) - p m z.1 k (fun _ => z.2)) =O[l ×ˢ ⊤]
      fun z => w z.1 ^ N * ‖z.2‖ ^ k

theorem Order.bounded {n : ℕ} (h : Order l w n A) (hw : Tendsto w l (𝓝 0)) :
    BoundedCoeff l A := by
  intro k
  refine (h k).trans (IsBigO.of_norm_eventuallyLE ?_)
  filter_upwards [hw.norm.eventually_le_const (show ‖(0 : ℝ)‖ < 1 by simp)] with t ht
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ht

theorem bounded_realize [CompleteSpace F] (hp : ∀ m, Order l w m (p m))
    (hw : Tendsto w l (𝓝 0)) : BoundedCoeff l (realize p w) := by
  intro k
  obtain ⟨m, hm⟩ := (realize_bound hp hw k 0).exists
  simp only [pow_zero] at hm
  have hq : (fun s => finiteSum p m s k) =O[l] fun _ => (1 : ℝ) :=
    IsBigO.fun_sum (A := fun i s => p i s k) fun i _ => (hp i).bounded hw k
  exact (hm.add hq).congr_left fun _ => sub_add_cancel _ _

theorem represents_realize [CompleteSpace F] (hp : ∀ m, Order l w m (p m))
    (hw : Tendsto w l (𝓝 0)) : Represents l w (realize p w) (finiteSum p) := by
  intro k N
  filter_upwards [realize_bound hp hw k N] with m hm
  let A := realize p w - finiteSum p m
  have he : (fun z : ι × E => ‖A z.1 k‖) =O[l ×ˢ ⊤] fun z => w z.1 ^ N :=
    hm.norm_left.comp_tendsto tendsto_fst
  have h₁ := (IsBigO.of_norm_le (term_bound (A ∘ Prod.fst) k Prod.snd)).trans
    (he.mul (isBigO_refl (fun z : ι × E => ‖z.2‖ ^ k) _))
  exact h₁

namespace Represents

theorem close (ha : Represents l w A p) (hb : Represents l w B p) : Close l w A B := by
  intro k N
  obtain ⟨_, h₁, h₂⟩ := ((ha k N).and (hb k N)).exists
  exact (h₁.sub h₂).congr_left fun _ => sub_sub_sub_cancel_right _ _ _

theorem add (ha : Represents l w A p) (B : Family ι E F) :
    Represents l w (B+A) (fun m => B+p m) := by
  intro k N
  filter_upwards [ha k N] with m hm
  refine hm.congr_left fun z => ?_
  simp only [Pi.add_apply, FormalMultilinearSeries.add_apply, _root_.add_apply,
    add_sub_add_left_eq_sub]

theorem product (ha : Represents l w A p) (L : F →L[ℝ] G →L[ℝ] H) {q : Family ι E G}
    (hq : BoundedCoeff l q) :
    Represents l w (Series.product L A q) (fun m => Series.product L (p m) q) := by
  intro k N
  filter_upwards [(eventually_all_finset (range (k+1))).mpr fun i _ => ha i N] with m hm
  simp only [Series.diag, ← sum_sub_distrib]
  refine IsBigO.fun_sum (A := fun i (z : ι × E) =>
    L (A z.1 i fun _ => z.2) (q z.1 (k-i) fun _ => z.2) -
    L (p m z.1 i fun _ => z.2) (q z.1 (k-i) fun _ => z.2)) ?_
  intro i hi
  have he := apply_bound ((L.isBigO_comp _ _).trans (hm i hi)) (term_uniform hq (k-i))
  simpa only [map_sub, sub_apply, mul_assoc, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] using! he

theorem evaluate {C : Family ι E (F →L[ℝ] G)} {P : ℕ → Family ι E (F →L[ℝ] G)}
    (hc : Represents l w C P) (hA : BoundedCoeff l A) :
    Represents l w (Series.apply C A) (fun m => Series.apply (P m) A) :=
  hc.product (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hA

end Represents
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
