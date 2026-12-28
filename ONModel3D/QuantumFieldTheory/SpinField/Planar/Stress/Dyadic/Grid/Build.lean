module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Result

/-! # A uniform root and common Haar orientation for the Gaussian network -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation

/-- Public heights in net coordinates. Their origin is the selected root.
The height law is independent of the offset, orientation and report noise. -/
structure Marks where
  Ω : Type
  [meas : MeasurableSpace Ω]
  law : ProbabilityMeasure Ω
  height : Ω → Site → ℝ
  measurable : ∀ i, Measurable fun ω => height ω i
  range : ∀ ω i, height ω i ∈ Set.Icc 1 2

attribute [instance] Marks.meas

namespace Net

variable (W : Window) (ν : Law) (H : Marks) (k : ℕ) (ℓ M : ℝ)

abbrev Public (H : Marks) := Point 2 × SpinGroup 3 × H.Ω

def law (H : Marks) : ProbabilityMeasure (Public H) :=
  ⟨Root.offsetLaw.toMeasure.prod ((uniformGroup 3).toMeasure.prod H.law.toMeasure),
    by infer_instance⟩

def table (ω : Public H) : Table (Index k M) where
  root := origin k M
  pos i := turn ω.2.1 (relative k i)
  signal u := W.channel ν (reach ℓ M) k ℓ ω.2.1 (H.height ω.2.2 u.1)
    (center k ℓ ω.1 ω.2.1 u.1) none u.2
  velocity i b j := W.channel ν (reach ℓ M) k ℓ ω.2.1 (H.height ω.2.2 i)
    (center k ℓ ω.1 ω.2.1 i) (some b) j

def plan : Plan where
  Ω := Public H
  I := Index k M
  law := law H
  data := table W ν H k ℓ M

theorem measurable_table : MeasurablePlan M (table W ν H k ℓ M) := by
  have hg : Measurable fun ω : Public H => ω.2.1 := measurable_fst.comp measurable_snd
  have hp (i : Site) : Measurable fun ω : Public H => turn ω.2.1 (relative k i) :=
    continuous_turn.measurable.comp (hg.prodMk measurable_const)
  have hc (i : Site) : Measurable fun ω : Public H => center k ℓ ω.1 ω.2.1 i :=
    (Root.measurable_offset.comp measurable_fst).add ((hp i).const_smul ℓ)
  have hh (i : Site) : Measurable fun ω : Public H => H.height ω.2.2 i :=
    (H.measurable i).comp (measurable_snd.comp measurable_snd)
  refine ⟨fun i => hp i, ?_, fun u => W.measurable_channel ν _ k ℓ hg (hh u.1) (hc u.1)
    none u.2, fun i b j => W.measurable_channel ν _ k ℓ hg (hh i) (hc i) (some b) j⟩
  intro n i
  simp only [Included, table, ← turn_sub, Geometry.interaction_radius, turn_radius]
  exact MeasurableSet.const _

variable {ν k ℓ M}

def variancePrice (W : Window) (k : ℕ) : ℝ := 27 * W.price k ^ 2

theorem regular_table (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ)
    (M : ℝ) (ω : Public H) :
    Regular ν (reach ℓ M) (Signal.rate (variancePrice W k)) (max 2 (variancePrice W k))
      (table W ν H k ℓ M ω) := by
  refine ⟨?_, fun u => Signal.field_dependsOn _ _ _, ?_, ?_⟩
  · simp only [table, origin, relative, show embed 0 = 0 by ext; simp [embed], smul_zero, turn_zero]
  · intro μ hμ u
    exact W.controlled_channel hν hk hℓ (H.range _ u.1).2 hμ _ _ _ _
  · intro i b j
    exact W.controlled_channel hν hk hℓ (H.range _ i).2 (Or.inl rfl) _ _ _ _

theorem valid_plan (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) :
    (plan W ν H k ℓ M).Valid ν M (Signal.rate (variancePrice W k))
      (max 2 (variancePrice W k)) (capacity k) (reach ℓ M) := by
  have hk' : 1 ≤ (k : ℝ) := by linarith
  refine ⟨measurable_table _ _ _ _ _ _, regular_table W H hν hk hℓ M, ?_,
    channels hk' hM⟩
  refine ⟨(box (reach ℓ M)).card * (W.price k * normalization ν ℓ), fun ω u σ => ?_⟩
  exact W.channel_bound ν _ hk' ℓ _ (H.range ω.2.2 (show Index k M from u.1).val).2 _ _ _ σ

/-- There are `k^3` roots per unit cube in net coordinates. -/
def reading (W : Window) (ν : Law) (H : Marks) (k : ℕ) : Network :=
  network ν ((k : ℝ) ^ 3) (plan W ν H k)

def bound (W : Window) (k : ℕ) : ℝ :=
  localPrice (Signal.rate (variancePrice W k)) (max 2 (variancePrice W k))
    (capacity k) ((k : ℝ) ^ 3)

theorem bound_pos (hk : 4 ≤ (k : ℝ)) : 0 < bound W k :=
  localPrice_pos (Signal.rate_pos _) ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    (capacity_pos k) (by positivity)

/-- The report schedule from the adjacent-scale comparison. -/
theorem localBound (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k : ℝ))
    {α κ A : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hδ : (1 / 200 : ℝ) * (α / 20) * κ < 1) (hA : 0 ≤ A) :
    LocalBound ν (reading W ν H k) (reportScale α κ) A 102 (bound W k) 24 := by
  have hb : (1 : ℝ) ≤ max 2 (variancePrice W k) :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  refine localBound_of_plan hν (Signal.rate_pos _) hb
    (by positivity : 0 < (k : ℝ) ^ 3) ?_
  filter_upwards [(tendsto_reportScale_length hα hκ hδ).eventually_ge_atTop 4] with n hn
  have hd : 1 ≤ depth A (reportScale α κ n) := by
    unfold depth
    rw [reportScale_log]
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hA
  exact ⟨lt_of_lt_of_le (by norm_num) hn, hd, valid_plan W H hν hk hn hd⟩

end Net

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
