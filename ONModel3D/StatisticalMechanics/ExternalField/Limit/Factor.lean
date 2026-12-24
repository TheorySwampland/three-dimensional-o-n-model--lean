module

public import ONModel3D.StatisticalMechanics.ExternalField.Limit.Split
import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini for the inserted site, and the partition function after the
inserted spin is replaced by the axis in its interaction. Its neighbours
then carry the exchange coefficient as an additional field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit

open MeasureTheory
open PhaseDiagram.Length (pole inner_pole)
open scoped InnerProductSpace

variable {N : ℕ+} {Λ : Finset Site} {p : Site} {e : Fin N}

theorem integral_split (hp : p ∉ Λ) (F : Pattern N Λ → ℝ) {G : Spin N → ℝ} (hG : Continuous G) :
    (∫ η, F (rest p Λ η) * G (tip p Λ η) ∂reference N (insert p Λ)) =
      (∫ ξ, F ξ ∂reference N Λ) * ∫ s, G s ∂sphereLaw N := by
  have hd : Disjoint ({p} : Finset Site) Λ := Finset.disjoint_singleton_left.mpr hp
  let e : Pattern N {p} × Pattern N Λ ≃ᵐ Pattern N (insert p Λ) :=
    MeasurableEquiv.piFinsetUnion (fun _ : Site => Spin N) hd
  have mp : MeasurePreserving e ((reference N {p}).prod (reference N Λ))
      (reference N (insert p Λ)) := measurePreserving_piFinsetUnion hd (fun _ => sphereLaw N)
  refine (mp.integral_comp e.measurableEmbedding
    (fun η => F (rest p Λ η) * G (tip p Λ η))).symm.trans ?_
  let i : ↥({p} : Finset Site) := ⟨p, Finset.mem_singleton_self p⟩
  have h1 (u : Pattern N {p}) (v : Pattern N Λ) : rest p Λ (e (u,v)) = v := by
    funext x
    exact Equiv.piFinsetUnion_right (fun _ => Spin N) hd (f := u) (g := v) x.property _
  have h2 (u : Pattern N {p}) (v : Pattern N Λ) : tip p Λ (e (u,v)) = u i :=
    Equiv.piFinsetUnion_left (fun _ => Spin N) hd (f := u) (g := v) i.property _
  have h3 : (∫ u, G (u i) ∂reference N {p}) = ∫ s, G s ∂sphereLaw N := by
    have he := measurePreserving_eval (fun _ : ↥({p} : Finset Site) => sphereLaw N) i
    rw [← he.map_eq, integral_map he.measurable.aemeasurable hG.aestronglyMeasurable]
  calc
    _ = ∫ q : Pattern N {p} × Pattern N Λ, G (q.1 i) * F q.2
        ∂(reference N {p}).prod (reference N Λ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun q => by
        rw [show q = (q.1,q.2) from rfl, h1, h2, mul_comm])
    _ = _ := (integral_prod_mul (μ := reference N {p}) (ν := reference N Λ)
      (fun u : Pattern N {p} => G (u i)) F).trans (by rw [h3, mul_comm])

/-- How often a site is a neighbour of `p`. -/
def count (p x : Site) : ℝ :=
  ∑ k : Fin 3, ((if x = p + hop k then 1 else 0) + if x = p - hop k then 1 else 0)

theorem count_nonneg (p x : Site) : 0 ≤ count p x :=
  Finset.sum_nonneg fun k _ => add_nonneg (by split <;> norm_num) (by split <;> norm_num)

theorem inner_near (e : Fin N) (ξ : Pattern N Λ) :
    ⟪pole e, near p (field Λ 0 ξ)⟫_ℝ = ∑ x : ↥Λ, count p x.val * (ξ x).val e := by
  have h1 (q : Site) : (field Λ 0 ξ q) e = ∑ x : ↥Λ, (if x.val = q then 1 else 0) * (ξ x).val e := by
    by_cases hq : q ∈ Λ
    · rw [Finset.sum_eq_single (⟨q,hq⟩ : ↥Λ)]
      · simp [field, hq]
      · intro x _ hx
        rw [ite_eq_right fun h => hx (Subtype.ext h), zero_mul]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [field, hq]
      · intro x _
        rw [ite_eq_right fun h : x.val = q => hq (h ▸ x.property), zero_mul]
  rw [inner_pole, near]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_add, Finset.sum_apply, Pi.add_apply, h1]
  simp only [← Finset.sum_add_distrib, ← add_mul]
  rw [Finset.sum_comm]
  simp only [count, Finset.sum_mul]

/-- The one-site factor of the inserted spin. -/
def soleSource (w A : Fin N → ℝ) (s : Spin N) : ℝ := ∑ j, (w j * s.val j - A j * (s.val j)^2)

theorem continuous_soleSource (w A : Fin N → ℝ) : Continuous (soleSource w A) := by
  have hc (j : Fin N) : Continuous fun s : Spin N => s.val j :=
    (EuclideanSpace.proj j).continuous.comp continuous_subtypeVal
  exact continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (hc j)).sub (continuous_const.mul ((hc j).pow 2))

/-- The action with the inserted spin replaced by the axis in the exchange. -/
def pinned (β : ℝ) (e : Fin N) (p : Site) (Λ : Finset Site) (w A : Profile N)
    (η : Pattern N (insert p Λ)) : ℝ :=
  action β Λ (w + ramp e (β • count p)) A (rest p Λ η) + soleSource (w p) (A p) (tip p Λ η)

theorem pinned_eq (β : ℝ) (e : Fin N) (p : Site) (Λ : Finset Site) (w A : Profile N)
    (η : Pattern N (insert p Λ)) :
    pinned β e p Λ w A η = action β Λ w A (rest p Λ η) +
      β * ⟪pole e, near p (field Λ 0 (rest p Λ η))⟫_ℝ + soleSource (w p) (A p) (tip p Λ η) := by
  have h1 := congrFun (action_line (Λ := Λ) β w A (ramp e (β • count p)) 0 1) (rest p Λ η)
  rw [one_smul, one_smul, add_zero, one_mul, source_ramp] at h1
  rw [pinned, h1, inner_near, Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem log_partition_pinned (β : ℝ) (e : Fin N) (hp : p ∉ Λ) (w A : Profile N) :
    Real.log (LeeYang.partition (pinned β e p Λ w A)) =
      pressure β Λ (w + ramp e (β • count p)) A +
        Real.log (∫ s, Real.exp (soleSource (w p) (A p) s) ∂sphereLaw N) := by
  have hc := continuous_soleSource (w p) (A p)
  have h1 : LeeYang.partition (pinned β e p Λ w A) =
      LeeYang.partition (action β Λ (w + ramp e (β • count p)) A) *
        ∫ s, Real.exp (soleSource (w p) (A p) s) ∂sphereLaw N := by
    unfold LeeYang.partition pinned
    simp only [Real.exp_add]
    exact integral_split hp (fun ξ => Real.exp (action β Λ (w + ramp e (β • count p)) A ξ))
      hc.rexp
  rw [h1, Real.log_mul (LeeYang.partition_pos (continuous_action _ _ _ _)).ne'
    (integral_exp_pos (hc.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))).ne', pressure]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit
end
