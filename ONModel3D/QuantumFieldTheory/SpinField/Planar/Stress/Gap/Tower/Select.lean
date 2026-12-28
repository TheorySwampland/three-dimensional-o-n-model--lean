module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Row

/-!
# Selecting a common slow radius for a point insertion

The accuracy index is free to carry additional estimates on separated
words. The diameter and the magnetic tolerance go to zero while the
radius in lattice units tends to infinity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

variable {B R : ℝ} {F : ℝ → ℕ → Observable} {r : ℝ → ℕ → ℕ}

structure Approximation (ν : ProbabilityMeasure (SpinConfiguration 2))
    (n : ℕ → ℕ) (p B R : ℝ) (F : ℝ → ℕ → Observable) (r : ℝ → ℕ → ℕ) : Prop where
  constant : 0 < B
  extent : 0 < R
  row : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, Row ν p B R (n j) (F t j) (r t j)
  large : ∀ᶠ t in 𝓝[>] (0 : ℝ), Tendsto (r t) atTop atTop
  small : ∀ k : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, k * r t j ≤ n j

def Fades (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Q : Tests) (n : ℕ → ℕ) (F : ℝ → ℕ → Observable) : Prop :=
  ∀ m : ℕ, ∀ d : ℝ, 0 < d → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
    Quiet ν Q m (n j) (F t j) d

def accuracy (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

theorem accuracy_pos (m : ℕ) : 0 < accuracy m := by
  unfold accuracy
  positivity

theorem accuracy_zero : Tendsto accuracy atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem choose_rows {H : ℕ → ℕ → ℝ → Prop}
    (h : ∀ m : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, H m j t) :
    ∃ (m : ℕ → ℕ) (t : ℕ → ℝ), Tendsto m atTop atTop ∧ Tendsto t atTop (𝓝[>] 0) ∧
      ∀ᶠ j in atTop, H (m j) j (t j) := by
  have he (k : ℕ) : ∃ s ∈ Set.Ioo 0 (accuracy k), ∀ᶠ j in atTop, H k j s :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (accuracy_pos k))).and (h k)).exists
  choose s hs hh using he
  obtain ⟨m, hm, hrow⟩ := Shell.Visitor.diagonal hh
  refine ⟨m, s ∘ m, hm, Tendsto.comp ?_ hm, hrow⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds accuracy_zero (fun k => (hs k).1.le) (fun k => (hs k).2.le),
      .of_forall fun k => (hs k).1⟩

theorem source_of_rows (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hB : 0 < B) (hR : 0 < R)
    {X : ℕ → Observable} {s : ℕ → ℕ}
    (hr : Tendsto s atTop atTop) (hs : ∀ k : ℕ, ∀ᶠ j in atTop, k * s j ≤ n j)
    (h : ∀ᶠ j in atTop, Row ν p B R (n j) (X j) (s j)) :
    ∃ V : PointSource n, V.Singlet ∧ V.Degree p ∧ V.X =ᶠ[atTop] X := by
  classical
  let Y : ℕ → Observable := fun j => if Row ν p B R (n j) (X j) (s j) then X j else 0
  have he : Y =ᶠ[atTop] X := h.mono fun _ hj => ite_eq_left hj
  have hy (j : ℕ) : IsScalarProbe (Y j) ∧ DependsOn (Y j) (box (s j) : Set Site) := by
    unfold Y
    split
    · next hj => exact ⟨hj.scalar, hj.support⟩
    · exact ⟨⟨.of_continuous continuous_const, ⟨0, fun _ _ _ => rfl⟩,
        fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  let V : PointSource n := ⟨Y, s, fun j => (hy j).1.bounded, fun j => (hy j).2, hs⟩
  refine ⟨V, fun j => (hy j).1, degree_of_rows hν ht hn hB hR hr ?_, he⟩
  filter_upwards [he, h] with j hj hj'
  change Row _ _ _ _ _ (Y j) (s j)
  rwa [hj]

theorem Approximation.select (h : Approximation ν n p B R F r)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hi : Fades ν Q n F)
    {P : ℕ → ℕ → ℝ → Prop}
    (hp : ∀ m : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, P m j t) :
    ∃ (V : PointSource n) (m : ℕ → ℕ) (t : ℕ → ℝ), V.Singlet ∧ V.Degree p ∧
      V.Invisible ν Q ∧ Tendsto m atTop atTop ∧ Tendsto t atTop (𝓝[>] 0) ∧
      ∀ᶠ j in atTop, V.X j = F (t j) j ∧ P (m j) j (t j) := by
  have he (m : ℕ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      Row ν p B R (n j) (F t j) (r t j) ∧ m ≤ r t j ∧ m * r t j ≤ n j ∧
      Quiet ν Q m (n j) (F t j) (accuracy m) ∧ P m j t := by
    filter_upwards [h.row, h.large, h.small m, hi m _ (accuracy_pos m), hp m]
      with t h₁ h₂ h₃ h₄ h₅
    exact h₁.and ((h₂.eventually_ge_atTop m).and (h₃.and (h₄.and h₅)))
  obtain ⟨m, t, hm, hzero, hh⟩ := choose_rows he
  have hg : Tendsto (fun j => r (t j) j) atTop atTop :=
    tendsto_atTop_mono' atTop (hh.mono fun _ e => e.2.1) hm
  have hs (k : ℕ) : ∀ᶠ j in atTop, k * r (t j) j ≤ n j := by
    filter_upwards [hh, hm.eventually_ge_atTop k] with j hj hk
    exact (Nat.mul_le_mul_right _ hk).trans hj.2.2.1
  obtain ⟨V, hV, hd, heq⟩ := source_of_rows (X := fun j => F (t j) j)
    hν ht hn h.constant h.extent hg hs (hh.mono fun _ e => e.1)
  refine ⟨V, m, t, hV, hd, ?_, hm, hzero, heq.and (hh.mono fun _ e => e.2.2.2.2)⟩
  intro k d hd'
  filter_upwards [heq, hh, hm.eventually_ge_atTop k,
    (accuracy_zero.comp hm).eventually_le_const hd'] with j hj he' hk hk'
  rw [hj]
  exact he'.2.2.2.1.mono hk hk'

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
