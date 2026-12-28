module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Truncation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Uniform

/-! Recover every coefficient on the full sphere from high-accuracy
tests at shrinking radii. The cutoff in the source can depend on the
tested coefficient, but the displacement stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}

theorem Translates.of_evaluation (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (ha : PositiveScale l a) (hx : Tendsto x l (𝓝 0))
    (he : ∀ y : ι × X → X, y =O[l ×ˢ ⊤] (a ∘ Prod.fst) → ∀ R : ℕ, ∀ᶠ m in atTop,
      (fun z => jet (q ∘ Prod.fst) m y z - jet (p ∘ Prod.fst) m
        (fun z => x z.1 + y z) z) =O[l ×ˢ ⊤] fun z => a z.1 ^ R) :
    Translates l a x p q := by
  intro k N
  induction k using Nat.strong_induction_on generalizing N with
  | _ k ih =>
    let r := fun s => a s ^ (N+1)
    let y : ι × X → X := Dilation.ray r
    let R := (N+1)*(k+1)
    have h₀ : Tendsto r l (𝓝 0) := by
      simpa only [zero_pow (Nat.succ_ne_zero N)] using ha.zero.pow (N+1)
    have hr : r =O[l] a := by
      have hh := norm_power ha.zero (show 1 ≤ N+1 by omega)
      simpa only [← norm_pow, pow_one, isBigO_norm_left, isBigO_norm_right] using hh
    have hy : y =O[l ×ˢ ⊤] (r ∘ Prod.fst) := Dilation.size _
    have hz := hy.trans_tendsto (h₀.comp tendsto_fst)
    have hi := (eventually_all_finset (range k)).mpr fun i h' => ih i (mem_range.mp h') R
    filter_upwards [he y (hy.trans (hr.comp_tendsto tendsto_fst)) R,
      eventually_ge_atTop k, hi] with m hm hkm hh
    let A := q - rebase p x m
    have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
    have h₁ : (fun z : ι × X => ∑ i ∈ range k, term (A ∘ Prod.fst) i y z)
        =O[l ×ˢ ⊤] fun z => a z.1 ^ R :=
      IsBigO.fun_sum (A := fun i => term (A ∘ Prod.fst) i y)
        fun i h' => Dilation.moving (p := A) (hh i h') ht hz
    have h₂ : jet (A ∘ Prod.fst) m y =O[l ×ˢ ⊤] fun z => a z.1 ^ R := by
      refine hm.congr_left fun z => ?_
      rw [show (fun z : ι × X => x z.1 + y z) =
        (fun z => (x ∘ Prod.fst) z + y z) from rfl,
        ← rebase_jet, ← rebase_reindex]
      simp only [A, jet_eq_sum, term, Function.comp_apply, Pi.sub_apply,
        FormalMultilinearSeries.sub_apply, _root_.sub_apply, sum_sub_distrib]
    have h₃ := lower (bounded_reindex (bounded_sub hq (rebase_bound hp hx m)) ht)
      hy (h₀.comp ht) hkm (le_refl (k+1))
    have h₄ : (fun z => jet (A ∘ Prod.fst) m y z - jet (A ∘ Prod.fst) k y z)
        =O[l ×ˢ ⊤] fun z => a z.1 ^ R := by
      simpa only [R, r, pow_mul, Function.comp_apply] using h₃
    have hd : term (A ∘ Prod.fst) k y =O[l ×ˢ ⊤] fun z => a z.1 ^ R := by
      refine ((h₂.sub h₄).sub h₁).congr_left fun z => ?_
      rw [sub_sub_cancel, jet_eq_sum, sum_range_succ, add_sub_cancel_left]
    have hs := Dilation.scale (p := A) (a := r)
      (ha.pos.mono fun _ hi => pow_pos hi _) (by
        simpa only [R, r, pow_mul] using hd)
    have hf := norm_power ha.zero (Nat.le_succ N)
    simp only [← norm_pow, isBigO_norm_left, isBigO_norm_right] at hf
    exact hs.trans ((hf.comp_tendsto ht).mul (isBigO_refl (fun z : ι × X => ‖z.2‖ ^ k) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
