module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Uniform charts for one local source and magnetic spectators

The source radius shrinks in physical units. A comparison with a
smaller fixed fractional radius gives a bound at any positive
physical prediction radius, without a uniform bound on the raw
source observable.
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
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ}

namespace PointSource

variable {V : PointSource n}

theorem support_vanishes (V : PointSource n) (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => (mesh (n j)).val * (V.r j : ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    V.support_fraction (half_pos hε)] with j hj hs
  have hp : 0 < (n j : ℝ) := Nat.cast_pos.mpr hj
  have hl : (V.r j : ℝ) ≤ ε / 2 * n j :=
    (Nat.cast_le.mpr hs).trans (Nat.floor_le (by positivity))
  rw [Real.dist_eq, sub_zero, mesh_val hj, abs_of_nonneg (by positivity), inv_mul_eq_div]
  exact ((div_le_iff₀ hp).mpr hl).trans_lt (half_lt_self hε)

private theorem smaller_radius (hn : Tendsto n atTop atTop) {r : ℕ → ℕ} {u ρ : ℝ}
    (hu : 0 < u) (huρ : u < ρ)
    (hr : Tendsto (fun j => (mesh (n j)).val * (r j : ℝ)) atTop (𝓝 ρ)) :
    ∀ᶠ j in atTop, ⌊u * n j⌋₊ ≤ r j := by
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hr.eventually_const_le huρ] with j hj hh
  rw [mesh_val hj, inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hj)] at hh
  exact (Nat.cast_le (α := ℝ)).mp ((Nat.floor_le (by positivity)).trans hh)

theorem Degree.bounded_at_radius (h : V.Degree p) (hn : Tendsto n atTop atTop)
    (ht : Current.BoundedTwist) {r : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hr : Tendsto (fun j => (mesh (n j)).val * (r j : ℝ)) atTop (𝓝 ρ)) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ j in atTop, prediction (V.X j) (r j) ≤ E := by
  obtain ⟨C, hC, he⟩ := h
  obtain ⟨u, ⟨hu, huρ⟩, hb⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Set.Ioo 0 ρ from
    Ioo_mem_nhdsGT hρ).and he).exists
  obtain ⟨D, hD, hc⟩ := predictionComparison ht
  refine ⟨D * (C * u ^ (-p)), by positivity, ?_⟩
  filter_upwards [hb, (fraction_grows hn hu).eventually hc, V.support_fraction hu,
    smaller_radius hn hu huρ hr] with j hj hcomp hs hl
  have hs' := (V.support j).mono (show (box (V.r j) : Set Site) ⊆ box ⌊u * n j⌋₊ from
    fun _ hi => mem_box_norm.mpr ((mem_box_norm.mp hi).trans (Nat.cast_le.mpr hs)))
  exact (hcomp _ (V.bounded j) hs' _ hl).trans (mul_le_mul_of_nonneg_left hj hD.le)

/-- All slots, including the distinguished insertion, may be translated. -/
def slots (V : PointSource n) (z : Spacing → Spacing) (l : Fin m → Fin 2) (j : ℕ) :
    Fin (m + 1) → Observable :=
  Fin.cons (V.X j) (Transfer.magnetic z (mesh (n j)) l)

def mixedWord (V : PointSource n) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (l : Fin m → Fin 2) (j : ℕ) : (Fin (m + 1) → Site) → ℝ :=
  Transfer.productWord ν (V.slots z l j)

theorem mixedWord_zero (V : PointSource n) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (l : Fin m → Fin 2) (j : ℕ) (x : Fin m → Site) :
    V.mixedWord ν z l j (Fin.cons 0 x) =
      pairing ν (V.X j) (spinWord z (mesh (n j)) l x) := by
  apply integral_congr_ae
  filter_upwards with σ
  have ht : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by
    funext v
    simp [QFTInfra.LatticeMaximalCorrelation.translate]
  simp only [slots, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ht,
    Transfer.magnetic, spinWord, QFTInfra.LatticeMaximalCorrelation.translate, add_zero]

theorem slots_bounded (V : PointSource n) (z : Spacing → Spacing) (l : Fin m → Fin 2)
    (j : ℕ) (i : Fin (m + 1)) : IsBoundedObservable (V.slots z l j i) := by
  cases i using Fin.cases with
  | zero => exact V.bounded j
  | succ a => exact (coordinate_bounded 0 (l a)).smul (z (mesh (n j))).val

theorem slots_support (V : PointSource n) (z : Spacing → Spacing) (l : Fin m → Fin 2)
    (j : ℕ) (i : Fin (m + 1)) :
    DependsOn (V.slots z l j i) (box (V.r j) : Set Site) := by
  cases i using Fin.cases with
  | zero => exact V.support j
  | succ a =>
    intro σ τ h
    simp only [slots, Fin.cons_succ, Transfer.magnetic, h 0 (mem_box_norm.mpr (by simp))]

theorem Degree.hasCharts (hd : V.Degree p) (hn : Tendsto n atTop atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (l : Fin m → Fin 2) :
    Difference.HasCharts (mesh ∘ n) (V.mixedWord ν z l) := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hr := V.support_vanishes hn
  have hX := V.slots_bounded z l
  have hB : Transfer.SquareBound ν (mesh ∘ n) (V.slots z l) := by
    refine Transfer.squareBound_of_wall hν (wall_of_twist hν ht) ha hX ?_ ?_
    · intro ρ r hρ hp
      filter_upwards [hr.eventually_lt hp hρ] with j hj i
      have hle : V.r j ≤ r j :=
        Nat.cast_le.mp (le_of_mul_le_mul_left hj.le (mesh (n j)).property)
      exact (V.slots_support z l j i).mono
        fun _ hx => mem_box_norm.mpr ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr hle))
    intro ρ r hρ hp i
    cases i using Fin.cases with
    | zero => exact hd.bounded_at_radius hn ht hρ hp
    | succ a =>
      obtain ⟨E, hE, he⟩ := spin_of_twist hν hS h ht _ _ _ ha hρ hp
      exact ⟨E, hE, he.mono (fun _ hk => hk (l a))⟩
  exact (hB.cutFamily (NonGaussian.Threshold.reflected hν).1 ha hX hr
    (V.slots_support z l)).hasCharts ha

end PointSource

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
