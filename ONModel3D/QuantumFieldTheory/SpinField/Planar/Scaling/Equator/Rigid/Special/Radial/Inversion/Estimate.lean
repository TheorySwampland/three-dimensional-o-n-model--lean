module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Limit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Pass to the stress limit under a compact product of smooth
tests. The insertion bound only depends on their separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Critical MeasureTheory Filter NonGaussian Metric Set QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Element (boxOf Admissible compact_boxOf)
open Planar.Stress.WardFlux (entry)
open FirstZero.Ball (integrate)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} (X : Column g)
    {n : ℕ} {f : Fin n → RealTest} {w : Point 2}


open Planar.Stress.Insertion.Radial.Mirror (active_entry)

def small (l : Fin n → Fin 2) (w : Point 2) (i j : Fin 3) (e : ℝ) :=
  placed g.Q l w (Selection.Network.Eliminate.Origin.Cap.Traction.scaled X.Δ e (X.table i j))

private theorem at_point (hf : Admissible f) (hw : 0 < w 0)
    (l : Fin n → Fin 2) (i j : Fin 3) {x : Config 2 n} (hx : x ∈ boxOf f) :
    Tendsto (fun e => small X l w i j e x) (𝓝[>] (0:ℝ)) (𝓝 (component X l w i j x)) := by
  have hc : X.table i j ∈ Table.Clean (Selection.Network.Mobius.Inner 0 Table.unit) :=
    Table.clean_mono (Table.inner_mono (by linarith only [Table.unit_pos])) (X.templates.clean i j)
  rw [component,Element.G,active_entry]
  exact insert_word X.system (X.tensor i j).property.1 hc (X.templates.low i j) l (injective hf hw hx)

private theorem small_bound (l : Fin n → Fin 2) (i j : Fin 3) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, 0 < e → 2*e < r → ∀ (x : Config 2 n),
      (∀ k m, k ≠ m → 10*(r+r) < dist (row w x k) (row w x m)) →
      |small X l w i j e x| ≤ C := by
  obtain ⟨C,hC,hb⟩ := Element.mark_bound X (n+1) hr
  refine ⟨C,hC,fun e he h₁ x hx => ?_⟩
  let μ : Fin (n+1) → Mark := Fin.cons (.inr (i,j)) (fun k => .inl (l k))
  have h := hb e he h₁ μ (row w x) hx
  rw [Fin.prod_univ_succ] at h
  simpa only [small,placed,row,μ,Fin.cons_zero,Fin.cons_succ,seed,place_leg,zero_add,
    Table.monic] using h

theorem stress_limit (hf : Admissible f) (hw : 0 < w 0)
    (l : Fin n → Fin 2) (i j : Fin 3) :
    Tendsto (fun e => integrate (small X l w i j e) f)
      (𝓝[>] (0:ℝ)) (𝓝 (integrate (component X l w i j) f)) := by
  obtain ⟨r,hr,hsep⟩ := gap hf hw
  obtain ⟨C,_,hc⟩ := small_bound X (w := w) l i j hr
  have hmag : Integrable (fun x : Config 2 n => ∏ k, f k (x k)) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := boxOf f) ?_).mp
      ((test_continuous f).continuousOn.integrableOn_compact (compact_boxOf hf.compact))
    exact fun x hx k _ => subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx k (Finset.mem_univ _))
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ 2*e < r := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with e he
    exact ⟨he.1,by linarith only [he.2]⟩
  unfold integrate
  refine tendsto_integral_filter_of_dominated_convergence _
    (he.mono fun e he' => ?_) (he.mono fun e he' => .of_forall fun x => ?_)
    (hmag.norm.const_mul C) (.of_forall fun x => ?_)
  · refine Integrable.aestronglyMeasurable
      ((integrableOn_iff_integrable_of_support_subset (test_support _)).mp
        ((ContinuousOn.mul ?_ (test_continuous f).continuousOn).integrableOn_compact
          (compact_boxOf hf.compact)))
    intro x hx
    have hv (k) : reflect x k ∉ ball w r := by
      have hk := hsep x hx k.succ 0 (Fin.succ_ne_zero k)
      simp only [row,Fin.cons_succ,Fin.cons_zero] at hk
      exact fun h => by linarith only [hr,hk,mem_ball.mp h]
    have h := Element.tends_value g (place_ball (scaled_ball X.templates i j he'.1 he'.2))
      l (Element.reverse_injective.comp (hf.injective hx)) hv (continuous_reflect.continuousAt)
    simp only [mul_comm _ (Table.place _ _)] at h
    exact h.mono_left nhdsWithin_le_nhds
  · rw [norm_mul,Real.norm_eq_abs (small _ _ _ _ _ _ _)]
    by_cases hx : (∏ k, f k (x k)) = 0
    · rw [hx,norm_zero,mul_zero,mul_zero]
    exact mul_le_mul_of_nonneg_right (hc e he'.1 he'.2 x
      (hsep x fun k _ => subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx k (Finset.mem_univ _))))
      (norm_nonneg _)
  by_cases hx : (∏ k, f k (x k)) = 0
  · simp only [hx,mul_zero]
    exact tendsto_const_nhds
  exact (at_point X hf hw l i j
    (fun k _ => subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx k (Finset.mem_univ _)))).mul_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
