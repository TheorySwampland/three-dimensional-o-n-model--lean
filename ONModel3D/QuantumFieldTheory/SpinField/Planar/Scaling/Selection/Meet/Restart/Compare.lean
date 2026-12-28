module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Distance
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Adjacent depths may start at different input scales. A
summable discrepancy of the conditional one-letter probabilities
already implies convergence of every finite output pattern. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open MeasureTheory Finset Filter Reference Reading
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type} {l : Filter ι} [l.NeBot] {p q : Letters A} {N : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {c d : ι → Site} {M L : ι → ℕ}
    {P : ∀ i, Recovery.Letter.Sensor A (c i) (M i)}
    {Q : ∀ i, Recovery.Letter.Sensor A (d i) (L i)}

omit [MeasurableSingletonClass A] in
theorem Samples.compare (hp : Samples l ν P p) (hq : Samples l ν Q q)
    {δ : ℝ} (h : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in l,
      (∫ σ, distance (P s) (Q s) i σ ∂ν.toMeasure) ≤ δ+ε) (v : Word A N) :
    |entries p (box N) v - entries q (box N) v| ≤ (box N).card * δ := by
  have ht : Tendsto (fun ε : ℝ => ((box N).card : ℝ) * (δ+ε)) (𝓝[>] 0)
      (𝓝 ((box N).card * δ)) := by
    have hz : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := δ)).add hz).const_mul
        ((box N).card:ℝ)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  refine le_of_tendsto (((hp _ v).sub (hq _ v)).abs) ?_
  have hh := eventually_all.mpr fun i : ↥(box N) => h i.val ε he
  filter_upwards [hh] with s hs
  exact (mass_distance ν (P s) (Q s) v).trans ((sum_le_sum fun i _ => hs i).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]))

theorem extend {u : ℕ → Letters A} (h : ∀ N (v : Word A N),
    ∃ x : ℝ, Tendsto (fun n => entries (u n) (box N) v) atTop (𝓝 x)) :
    ∃ T : Table A, ∀ S x, Tendsto (fun n => entries (u n) S x) atTop (𝓝 (T S x)) := by
  suffices ∀ (S : Finset Site) (x : ↥S → A), ∃ v : ℝ,
      Tendsto (fun n => entries (u n) S x) atTop (𝓝 v) by
    choose T hT using this
    exact ⟨T,hT⟩
  intro S x
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box S).exists
  choose t ht using h N
  let W := univ.filter fun y => project (A := A) hN y = x
  exact ⟨_,(tendsto_finsetSum W fun y _ => ht y).congr fun n => fiber (u n).toMeasure hN x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
