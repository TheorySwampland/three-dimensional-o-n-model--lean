module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope.Loss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Test uniformly over all radii below a sufficiently small reciprocal power. This retains arbitrary fixed polynomial costs without choosing a radius sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope

open Filter Asymptotics Finset Real
open Meet (PositiveScale window)
open Meet.Green (Slow rate_pos rate_small)
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Classical Topology

variable {I : Type} {l : Filter I} {y f g : I → ℝ} {r s : I → ℕ}
    {δ C : ℝ} {k a b : ℕ}

def tests (hy : PositiveScale l y) : Filter (I × ℕ) where
  sets := {S | ∃ τ > (0:ℝ), ∀ᶠ i in l, ∀ n : ℕ, (n:ℝ) ≤ y i ^ (-τ) → (i,n) ∈ S}
  univ_sets := ⟨1,one_pos,.of_forall fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro S T ⟨τ,hτ,h⟩ ht
    exact ⟨τ,hτ,h.mono fun _ hs n hn => ht (hs n hn)⟩
  inter_sets := by
    rintro S T ⟨τ,hτ,h⟩ ⟨σ,hσ,g⟩
    refine ⟨min τ σ,lt_min hτ hσ,?_⟩
    filter_upwards [h,g,hy.pos,hy.zero.eventually_le_const one_pos] with i hi hj hp hu n hn
    exact ⟨hi n (hn.trans (rpow_le_rpow_of_exponent_ge hp hu (neg_le_neg (min_le_left ..)))),
      hj n (hn.trans (rpow_le_rpow_of_exponent_ge hp hu (neg_le_neg (min_le_right ..))))⟩

theorem tested {hy : PositiveScale l y} {P : I × ℕ → Prop} :
    (∀ᶠ i in tests hy, P i) ↔
      ∃ τ > (0:ℝ), ∀ᶠ i in l, ∀ n : ℕ, (n:ℝ) ≤ y i ^ (-τ) → P (i,n) := Iff.rfl

theorem visit (hy : PositiveScale l y) : Tendsto Prod.fst (tests hy) l :=
  tendsto_def.mpr fun _ h => tested.mpr ⟨1,one_pos,
    (show ∀ᶠ _i in l, _ from h).mono fun _ hi _ _ => hi⟩

theorem positive (hy : PositiveScale l y) : PositiveScale (tests hy) (y ∘ Prod.fst) :=
  ⟨(visit hy).eventually hy.pos,hy.zero.comp (visit hy)⟩

theorem slow (hy : PositiveScale l y) :
    Slow (tests hy) (y ∘ Prod.fst) (fun i => (i.2:ℝ)) := by
  intro δ hδ
  apply IsBigO.of_norm_eventuallyLE
  refine tested.mpr ⟨δ,hδ,?_⟩
  filter_upwards [hy.pos] with i hi n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine hn.trans ?_
  rw [Real.rpow_def_of_pos hi,Meet.rate,exp_le_exp,window]
  change log (y i)* -δ ≤ - -δ*(1-log (y i))
  linarith only [hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope
end
