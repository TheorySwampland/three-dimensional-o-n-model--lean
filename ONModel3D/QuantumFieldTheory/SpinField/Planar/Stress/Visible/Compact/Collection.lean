module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Profile

/-!
# Joint extraction for a countable collection of local sources

Allow every finite word, with any repetitions. The support radius of a
fixed word can be taken to be the sum of the slot radii. This radius
still vanishes in physical units.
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


namespace PointSource

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ} {m : ℕ}
    {ι : Type} {V : ι → PointSource n} {p : ι → ℝ}

/-- Read the translated product at the given scale. -/
def reading (ν : ProbabilityMeasure (SpinConfiguration 2))
    (V : ι → PointSource n) (l : Fin m → ι) (j : ℕ) (x : Fin m → Site) : ℝ :=
  Transfer.productWord ν (fun i => (V (l i)).X j) x

theorem reading_charts (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ i, (V i).Degree (p i)) (l : Fin m → ι) :
    Difference.HasCharts (mesh ∘ n) (reading ν V l) := by
  let X := fun j i => (V (l i)).X j
  let R (j : ℕ) := ∑ i, (V (l i)).r j
  have hR : Tendsto (fun j => (mesh (n j)).val * (R j : ℝ)) atTop (𝓝 0) := by
    simpa only [R, Nat.cast_sum, Finset.mul_sum, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => (V (l i)).support_vanishes hn)
  have hX : ∀ j i, IsBoundedObservable (X j i) := fun j i => (V (l i)).bounded j
  have hs (j i) : DependsOn (X j i) (box (R j) : Set Site) := by
    have hle : (V (l i)).r j ≤ R j :=
      Finset.single_le_sum (f := fun k => (V (l k)).r j)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
    exact ((V (l i)).support j).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hle))
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hB : Transfer.SquareBound ν (mesh ∘ n) X := by
    refine Transfer.squareBound_of_wall hν (wall_of_twist hν ht) ha hX ?_ ?_
    · intro ρ r hρ hp
      filter_upwards [hR.eventually_lt hp hρ] with j hj i
      have hle : R j ≤ r j :=
        Nat.cast_le.mp (le_of_mul_le_mul_left hj.le (mesh (n j)).property)
      exact (hs j i).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hle))
    exact fun {_ _} hρ hp i => (hd (l i)).bounded_at_radius hn ht hρ hp
  exact (hB.cutFamily (NonGaussian.Threshold.reflected hν).1 ha hX hR hs).hasCharts ha

/-- A kernel of all finite products of the selected sources. -/
abbrev Collection (ι : Type) := ∀ m : ℕ, (Fin m → ι) → Config 2 m → ℝ

/-- Analyticity and convergence on a common subsequence for every source word. -/
structure Joint (ν : ProbabilityMeasure (SpinConfiguration 2)) (V : ι → PointSource n)
    (H : Collection ι) : Prop where
  analytic : ∀ {m : ℕ} (l : Fin m → ι) {y : Config 2 m}, Function.Injective y →
    AnalyticAt ℝ (H m l) y
  converges : ∀ {β : ℕ → ℕ}, Tendsto β atTop atTop → ∀ {m : ℕ} (l : Fin m → ι)
    (I : List (Fin m × Fin 3)), Difference.Converges (mesh ∘ n ∘ β)
      (reading ν V l ∘ β) I 1 (derivatives I (H m l))

theorem exists_joint [Countable ι] (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hd : ∀ i, (V i).Degree (p i)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (H : Collection ι),
      Joint ν (fun i => (V i).along hφ.tendsto_atTop) H := by
  let I := Σ m : ℕ, Fin m → ι
  let F := fun i : I => reading ν V i.2
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hf : ∀ i : I, Difference.HasCharts (mesh ∘ n) (F i) :=
    fun i => reading_charts hν ht hn hd i.2
  obtain ⟨φ, hφ, hφd⟩ := Compact.dense_subsequence (d := fun i : I => i.1) (F := F) hf ha
  let a := mesh ∘ n ∘ φ
  let U := fun i => (V i).along hφ.tendsto_atTop
  have hA : Vanishing a := ha.comp hφ.tendsto_atTop
  have hc {m : ℕ} (l : Fin m → ι) : Compact.OnDense a (reading ν U l) := hφd ⟨m, l⟩
  have hh {m : ℕ} (l : Fin m → ι) : Difference.HasCharts a (reading ν U l) :=
    Compact.reindex_charts (hf ⟨m, l⟩) hφ.tendsto_atTop
  refine ⟨φ, hφ, fun _ l => Compact.pointLimit a (reading ν U l), ?_, ?_⟩
  · exact fun {_} l {_} hy => (hc l).analytic (hh l) hA hy
  exact fun {_} hβ {_} l I => (hc l).differences (hh l) hA hβ I

end PointSource

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
