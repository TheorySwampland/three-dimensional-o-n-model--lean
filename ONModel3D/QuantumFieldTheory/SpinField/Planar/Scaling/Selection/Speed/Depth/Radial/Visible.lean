module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Record.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence.Reading

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Asymptotics Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ}

/-- A countable set of separated magnetic words is visible on the real
record. Its projections may have different norms or different cutoffs. -/
def Visible (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (s₀ ℓ : ℝ) {V : Type*} [TopologicalSpace V] (z : ℕ → V) (o : V) : Prop :=
  ∃ t : ℕ → Separate.Test,
    (∀ P ∈ clusterLaws ν S p, (∀ j, Separate.read (t j) P = Separate.read (t j) Q) → P = Q) ∧
    ∀ j, ∃ F : V → ℝ, ContinuousAt F o ∧
      Tendsto (fun n => measurement ν S p (t j) (mesh s₀ ℓ n) - F (z n)) atTop (𝓝 0)

variable {V : Type*} [TopologicalSpace V] {z : ℕ → V} {o : V}

theorem Visible.of_all
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)
    (hobs : ∀ i : Separate.Test, ∃ F : V → ℝ, ContinuousAt F o ∧
      Tendsto (fun n => measurement ν S p i (mesh s₀ ℓ n) - F (z n)) atTop (𝓝 0)) :
    Visible ν S p Q s₀ ℓ z o := by
  obtain ⟨D,hD⟩ := Record.separate hν hS hp hQ
  exact ⟨D,hD,fun j => hobs (D j)⟩

theorem Visible.identify
    (ho : Visible ν S p Q s₀ ℓ z o)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hQ : Q ∈ clusterLaws ν S p)
    (hz : Tendsto z (visit ν S p Q s₀ ℓ) (𝓝 o))
    (hvisit : (visit ν S p Q s₀ ℓ).NeBot) :
    ∀ a : ℕ → ℕ, Tendsto a atTop atTop → Tendsto (z ∘ a) atTop (𝓝 o) →
      Tendsto (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (a j))) atTop (𝓝 Q) := by
  obtain ⟨t,ht,hf⟩ := ho
  exact Convergence.identify_of_tests hν hS hp hℓ hQ hz hvisit t ht hf

/-- Keep a copy of the weighted magnetic record in any larger
observation space. No condition is imposed on its other components. -/
theorem visible_record
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (s₀ : ℝ) :
    ∃ (D : ℕ → Separate.Test) (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
      (hz : ∀ n j, |measurement ν S p (D j) (mesh s₀ ℓ n)| ≤ B j),
      ∀ Q ∈ clusterLaws ν S p, ∀ L : ℕ → ℝ, Tendsto L atTop atTop →
      ∀ (z : ℕ → V) (o : V) (π : V → Record.V), ContinuousAt π o →
      (π ∘ z =ᶠ[atTop] Record.data ν S p s₀ ℓ D B hB hz L) → Visible ν S p Q s₀ ℓ z o := by
  obtain ⟨D,hD⟩ := Record.separate_all hν hS hp
  have h (j : ℕ) :
      ∃ B ≥ (0:ℝ), ∀ n, |measurement ν S p (D j) (mesh s₀ ℓ n)| ≤ B := by
    obtain ⟨C,hC,h⟩ := Observation.bounded_read hν hS hp (D j)
    let x := measurement ν S p (D j) ∘ mesh s₀ ℓ
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_time s₀ hℓ).eventually h)
    have hp' : 0 ≤ ∑ i ∈ Finset.range N, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨_,add_nonneg hC hp',fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (hN _ hn).trans (le_add_of_nonneg_right hp')
    exact (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (lt_of_not_ge hn))).trans (le_add_of_nonneg_left hC)
  choose B hB hz using h
  refine ⟨D,B,hB,fun n j => hz j n,fun Q hQ L hL z o π hπ he =>
    ⟨D,fun P hP => hD P hP Q hQ,fun j => ?_⟩⟩
  let c := Real.exp (-(j:ℝ)) / (1 + B j)
  have hc : c ≠ 0 := (div_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg one_pos (hB j))).ne'
  refine ⟨fun x => c⁻¹ * Record.space.read j (π x),
    continuousAt_const.mul ((Record.space.read j).continuous.continuousAt.comp hπ),?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he,hL.eventually_ge_atTop (j:ℝ)] with n hn hL'
  simp only [Function.comp_apply] at hn
  rw [hn,Record.read_apply,Record.data_apply,
    ite_eq_left hL',inv_mul_cancel_left₀ hc,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
