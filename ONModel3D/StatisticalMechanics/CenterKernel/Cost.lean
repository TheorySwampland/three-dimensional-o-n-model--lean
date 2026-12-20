module

public import ONModel3D.StatisticalMechanics.CenterKernel.Strip
public import ONModel3D.StatisticalMechanics.CenterKernel.SignalCost

/-! Measure the cost of a neighboring pair using only a coupling of the
strip. No extension to the outer parts of the two columns is needed,
center-kernel/latent.md, lines 48–63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)} {T : Finset Site} {I : Finset LatticeBond}
    {J : Finset Site} {π : ProbabilityMeasure (Pattern N J × Pattern N J)}

def charge (π : ProbabilityMeasure (Pattern N J × Pattern N J)) (ω : SpinConfiguration N)
    (S T : Finset Site) :=
  ∫ z, distance S (fillRegion J ω z.1) (fillRegion J ω z.2) +
    distance T (fillRegion J ω z.1) (fillRegion J ω z.2) ∂π.toMeasure

theorem continuous_charge (ω : SpinConfiguration N) (S T : Finset Site) (J : Finset Site) :
    Continuous (fun z : Pattern N J × Pattern N J =>
      distance S (fillRegion J ω z.1) (fillRegion J ω z.2) +
      distance T (fillRegion J ω z.1) (fillRegion J ω z.2)) := by
  have hc (D) : Continuous (fun z : Pattern N J × Pattern N J =>
      distance D (fillRegion J ω z.1) (fillRegion J ω z.2)) :=
    by
      unfold distance
      have hu : Continuous (fillRegion J ω) := continuous_fill J ω
      fun_prop
  exact (hc S).add (hc T)

theorem Cut.signal_cost (h : Cut D S T U V) (hβ : 0 ≤ β)
    (π : ProbabilityMeasure (Pattern N J × Pattern N J)) (ω : SpinConfiguration N) :
    (∫ z, ‖total D (bridges D U) β (fillRegion J ω z.1) -
      total D (bridges D U) β (fillRegion J ω z.2)‖^2 ∂π.toMeasure) ≤
      2 * β * charge π ω S T := by
  have hc := (continuous_total D (bridges D U) β).comp (continuous_fill J ω)
  unfold charge
  rw [← integral_const_mul]
  exact integral_mono
    ((((hc.comp continuous_fst).sub (hc.comp continuous_snd)).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((continuous_charge ω S T J).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    (fun _ => h.signal_le hβ _ _)

theorem sum_charge (k : Fin 3) (L : ℕ) (m : Mode) {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b)
    (π : ProbabilityMeasure (Pattern N (strip k L m a b) × Pattern N (strip k L m a b)))
    (ω : SpinConfiguration N) :
    (∑ j ∈ Finset.Ico a b, charge π ω (skin k L m j) (skin k L m (j+1))) ≤
      2 * ∫ z, squared (strip k L m a b) z ∂π.toMeasure := by
  let J := strip k L m a b
  let f (j : ℕ) (z : Pattern N J × Pattern N J) :=
    distance (skin k L m j) (fillRegion J ω z.1) (fillRegion J ω z.2) +
    distance (skin k L m (j+1)) (fillRegion J ω z.1) (fillRegion J ω z.2)
  have hi (j : ℕ) (_ : j ∈ Finset.Ico a b) : Integrable (f j) π.toMeasure :=
    (continuous_charge ω _ _ J).integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∑ j ∈ Finset.Ico a b, ∫ z, f j z ∂π.toMeasure) ≤ _
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hi)
    (((continuous_squared J).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) ?_
  intro z
  exact (distance_sum k L m ha hb (fillRegion J ω z.1) (fillRegion J ω z.2)).trans_eq
    (congrArg (2 * ·) (distance_fill J ω z))

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
