module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Result

/-!
# Selecting one lattice schedule for all mixed stress words

Each row tests finitely many word lengths, labels and dense probes.
The physical width limit followed by the lattice approximation gives
compatibility of the row. Additional compatible conditions are retained.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction TopologicalSpace
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule width physical Compatible)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ}

namespace Realize

theorem sample_close (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hn : Tendsto n atTop atTop) (l : Fin m → Letter) (y : Config 2 m)
    (hy : Function.Injective y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      dist (sample ν z Δ B (n j) (width t (mesh (n j))) l y)
        (Multiple.kernel ν z Δ B m (Sum.map id Insertion.pair ∘ l) y) < ε := by
  let s := Sum.map id Insertion.pair ∘ l
  have ha := Multiple.lattice_limit hν hS h B m s y hy
  have hb := Multiple.width_limit hν hS h ht B m s y hy
  have hg := UniqueCFT.tendsto_pos_mul_zero (by positivity : 0 < Real.sqrt 2)
  filter_upwards [hg.eventually ha, hg.eventually (Metric.tendsto_nhds.mp hb ε hε)]
    with t h₁ h₂
  have hu := (h₁ _ (tendsto_meshConfig y)).comp ((tendsto_sub_atTop_nat 1).comp hn)
  filter_upwards [hu.eventually (Metric.isOpen_ball.mem_nhds h₂)] with j hj
  have he := sample_eq ν z Δ B (Real.sqrt 2 * t) (n j) l y
  rw [mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)] at he
  rw [he]
  exact hj

def row (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) (Δ B : ℝ)
    (n : ℕ → ℕ) (J j : ℕ) (r : ℕ+) : Prop :=
  ∀ m ≤ J, ∀ (l : Fin m → Letter), ∀ i ≤ J, Function.Injective (denseSeq (Config 2 m) i) →
    dist (sample ν z Δ B (n j) r l (denseSeq (Config 2 m) i))
      (Multiple.kernel ν z Δ B m (Sum.map id Insertion.pair ∘ l) (denseSeq (Config 2 m) i)) <
        1 / ((J:ℝ)+1)

theorem compatible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hn : Tendsto n atTop atTop) :
    Compatible (mesh ∘ n) (row ν z Δ B n) := by
  intro J
  have hb (m : ℕ) (l : Fin m → Letter) (i : ℕ) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, Function.Injective (denseSeq (Config 2 m) i) →
        dist (sample ν z Δ B (n j) (width t (mesh (n j))) l (denseSeq (Config 2 m) i))
          (Multiple.kernel ν z Δ B m (Sum.map id Insertion.pair ∘ l) (denseSeq (Config 2 m) i)) <
            1 / ((J:ℝ)+1) := by
    by_cases hi : Function.Injective (denseSeq (Config 2 m) i)
    · filter_upwards [sample_close hν hS h ht B hn l _ hi
        (by positivity : 0 < 1 / ((J:ℝ)+1))] with _ ht
      exact ht.mono fun _ hj _ => hj
    exact .of_forall fun _ => .of_forall fun _ h' => (hi h').elim
  have hu := (eventually_all_finite (Set.finite_Iic J)).mpr
    (fun m _ => eventually_all.mpr fun l =>
      (eventually_all_finite (Set.finite_Iic J)).mpr fun i _ => hb m l i)
  filter_upwards [hu] with t ht
  exact (eventually_all_finite (Set.finite_Iic J)).mpr fun m hm =>
    eventually_all.mpr fun l =>
      (eventually_all_finite (Set.finite_Iic J)).mpr fun i hi => ht m hm l i hi

theorem matched_of_rows {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hr : ∀ᶠ j in atTop, row ν z Δ B n (u j) j (R j)) : Matched ν z Δ B n R := by
  intro m l i hi
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hu
  filter_upwards [hr, hu.eventually_ge_atTop m, hu.eventually_ge_atTop i,
    hδ.eventually_lt_const hε] with j hj hm h₁ h₂
  exact (hj m hm l i h₁ hi).trans h₂

end Realize

/-- The mixed kernel and the uniform one-stress estimates can be
selected together with any compatible sequence of finite tests. -/
theorem select_matched_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hn : Tendsto n atTop atTop)
    {P : ℕ → ℕ → ℕ+ → Prop} (hp : Compatible (mesh ∘ n) P) :
    ∃ R C, Schedule Δ B z (mesh ∘ n) R C ∧ Matched ν z Δ B n R ∧
      Shell.Visitor.Uniform ν z K Δ B (mesh ∘ n) R ∧
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ᶠ j in atTop, P (u j) j (R j) := by
  have ha := Realize.compatible hν hS h ht B hn
  have hc : Compatible (mesh ∘ n) (fun J j r => Realize.row ν z Δ B n J j r ∧ P J j r) := by
    intro J
    filter_upwards [ha J, hp J] with t h₁ h₂ using h₁.and h₂
  obtain ⟨R,C,hs,hU,u,hu,hr⟩ := Shell.Visitor.select_uniform hν hS h ht B
    (mesh_vanishing.comp hn) hc
  exact ⟨R,C,hs,Realize.matched_of_rows hu (hr.mono fun _ hj => hj.1),
    hU,u,hu,hr.mono fun _ hj => hj.2⟩

theorem select_matched (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hn : Tendsto n atTop atTop)
    {P : ℕ → ℕ → ℕ+ → Prop} (hp : Compatible (mesh ∘ n) P) :
    ∃ R C, Schedule Δ B z (mesh ∘ n) R C ∧ Matched ν z Δ B n R ∧
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ᶠ j in atTop, P (u j) j (R j) := by
  obtain ⟨R,C,hs,hm,_,hp'⟩ := select_matched_uniform hν hS h ht B hn hp
  exact ⟨R,C,hs,hm,hp'⟩

theorem exists_matched (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hn : Tendsto n atTop atTop) :
    ∃ R C, Schedule Δ B z (mesh ∘ n) R C ∧ Matched ν z Δ B n R := by
  obtain ⟨R,C,hs,hm,_⟩ := select_matched hν hS h ht B hn
    (P := fun _ _ _ => True) (fun _ => .of_forall fun _ => .of_forall fun _ => trivial)
  exact ⟨R,C,hs,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
