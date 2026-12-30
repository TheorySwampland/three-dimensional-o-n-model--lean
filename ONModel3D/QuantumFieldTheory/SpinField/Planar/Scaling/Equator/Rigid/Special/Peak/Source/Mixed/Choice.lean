module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Chart
import Mathlib.Tactic.Choose

/-! Select meshes obeying all earlier wall bounds, with the
current wall shrinking to zero. Extra countably many observations
may be prescribed in the same selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

variable {m : ℕ} {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X : ℕ → Fin m → Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

def Walls (u : Ultrafilter ℕ) (N : ℕ → ℕ) (X : ℕ → Fin m → Observable) : Prop :=
  ∀ i, ∀ r ∈ Ioc (0 : ℝ) 1, ∃ B > 0,
    Priced ↑u (fun j => ⌊r * N j⌋₊) (fun j => X j i) B

def Selectable (u : Ultrafilter ℕ) (a : ℕ → Spacing)
    (F : ℕ → (Fin m → Site) → ℝ) : Prop :=
  ∀ R : ℕ → ℕ → Prop, (∀ n, ∀ᶠ j in u, R n j) → ∃ k : ℕ → ℕ,
    (∀ n, R n (k n)) ∧ Vanishing (a ∘ k) ∧ Difference.HasCharts (a ∘ k) (F ∘ k)

theorem Walls.selectable (h : Walls u N X) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto N u atTop) :
    Selectable u (mesh ∘ N) (product ν X) := by
  choose B hB he using fun n i => h i (fraction n) (fraction_mem n)
  let P (n j : ℕ) (i : Fin m) := IsBoundedObservable (X j i) ∧
    DependsOn (X j i) (box (width n (N j)) : Set Site) ∧
    prediction (X j i) (width n (N j)) ≤ B n i
  have hp (n : ℕ) : ∀ᶠ j in u, ∀ i, P n j i :=
    eventually_all.mpr (fun i => he n i)
  intro R hR
  have hh (n : ℕ) : ∃ j, R n j ∧ n ≤ N j ∧ ∀ b ∈ Finset.range (n + 1), ∀ i, P b j i :=
    ((hR n).and ((hn.eventually_ge_atTop n).and
      ((eventually_all_finset _).mpr (fun b _ => hp b)))).exists
  choose k hk h₁ h₂ using hh
  have hN : Tendsto (N ∘ k) atTop atTop := tendsto_atTop_mono h₁ tendsto_id
  refine ⟨k, hk, mesh_vanishing.comp hN, selected_charts (N := N ∘ k) (X := X ∘ k)
    hν ht hN ?_ ?_⟩
  · intro j i
    exact ⟨(h₂ j j (Finset.mem_range.mpr (Nat.lt_succ_self j)) i).1,
      (h₂ j j (Finset.mem_range.mpr (Nat.lt_succ_self j)) i).2.1⟩
  · intro n i
    refine ⟨B n i, hB n i, ?_⟩
    filter_upwards [eventually_ge_atTop n] with j hj
    exact h₂ j n (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) i

variable {a : ℕ → Spacing} {F : ℕ → (Fin m → Site) → ℝ}

theorem Selectable.bounded (h : Selectable u a F) {y : Config 2 m} (hy : Function.Injective y) :
    ∃ M : ℝ, ∀ᶠ j in u, |Gap.Compact.atPoint a F y j| ≤ M := by
  by_contra hn
  have hh (n : ℕ) : ∀ᶠ j in u, (n : ℝ) < |Gap.Compact.atPoint a F y j| := by
    have h₀ : ¬∀ᶠ j in u, |Gap.Compact.atPoint a F y j| ≤ (n : ℝ) :=
      fun he => hn ⟨n, he⟩
    exact (not_eventually.mp h₀).eventually.mono fun _ h' => lt_of_not_ge h'
  obtain ⟨k, hk, ha, hc⟩ := h _ hh
  obtain ⟨M, _, hb⟩ := Gap.Compact.eventual_bound hc ha hy
  obtain ⟨j, hj, hj'⟩ := (hb.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop M)).exists
  exact (hk j).not_ge (hj.trans hj')

theorem Selectable.value (h : Selectable u a F) {y : Config 2 m} (hy : Function.Injective y) :
    Tendsto (Gap.Compact.atPoint a F y) (u : Filter ℕ)
      (𝓝 (limUnder (u : Filter ℕ) (Gap.Compact.atPoint a F y))) := by
  obtain ⟨M, hM⟩ := h.bounded hy
  have hm : Icc (-M) M ∈ u.map (Gap.Compact.atPoint a F y) :=
    Ultrafilter.mem_map.mpr (hM.mono fun _ hj => abs_le.mp hj)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨x, hx⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
