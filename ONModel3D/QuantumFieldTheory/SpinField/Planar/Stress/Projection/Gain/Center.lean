module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound

/-!
# Centering a reflection pairing

Subtracting the mean removes exactly its square from a reflection
pairing. This permits a geometric iteration in which only the
bounded terms are centered, and the terminal prediction is unchanged.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Mesh.Grid (centered)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ProbabilityTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

/-- A bound for bounded invariant tests with the mean removed at the output. -/
def EvenBounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (p C : ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ r : ℕ in atTop, ∀ X : Observable, IsScalarProbe X →
    DependsOn X (box r : Set Site) → ∀ M : ℝ, (∀ σ, |X σ| ≤ M) →
    ∀ s : ℕ, k*r ≤ s → mirror ν (centered ν X) s ≤ C * ((r : ℝ)/s) ^ p * M

theorem inBox_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (hX : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) : InBox ν r X := by
  obtain ⟨hm, C, hc⟩ := hX
  exact ⟨hm, MemLp.of_bound hm.aestronglyMeasurable C (.of_forall fun σ => by
    simpa only [Real.norm_eq_abs] using hc σ), hs⟩

theorem InBox.centered (h : InBox ν r X) : InBox ν r (Mesh.Grid.centered ν X) :=
  h.sub (.const _ _ _)

theorem centered_add (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    centered ν (X + Y) = centered ν X + centered ν Y := by
  funext σ
  simp only [centered, Pi.add_apply, integral_add (hX.integrable ν) (hY.integrable ν)]
  ring

theorem centered_square (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X) (hr : r ≤ s) :
    mirror ν (centered ν X) s ^ 2 =
      mirror ν X s ^ 2 - (∫ σ, X σ ∂ν.toMeasure) ^ 2 := by
  have hθ := axis.mirror_preserving (Threshold.reflected hν).1 (2 * s)
  have hi : MemLp (axis.reflect (2 * s) X) 2 ν.toMeasure :=
    hX.memLp.comp_measurePreserving hθ
  rw [square hν hX.centered hr, square hν hX hr, add_sub_cancel_right]
  have hz : (∫ σ, centered ν X σ ∂ν.toMeasure) = 0 := by
    simp only [centered, integral_sub (hX.memLp.integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero]
  let c := ∫ σ, X σ ∂ν.toMeasure
  change covariance (X - fun _ => c) (axis.reflect (2 * s) X - fun _ => c) ν.toMeasure = _
  rw [covariance_sub_left hX.memLp (memLp_const _) (hi.sub (memLp_const _)),
    covariance_const_left, sub_zero, covariance_sub_right hX.memLp hi (memLp_const _),
    covariance_const_right, sub_zero]
  rfl

theorem centered_le (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X) (hr : r ≤ s) :
    mirror ν (centered ν X) s ≤ mirror ν X s := by
  refine le_of_sq_le_sq ?_ (mirror_nonneg _ _ _)
  rw [centered_square hν hX hr]
  exact sub_le_self _ (sq_nonneg _)

theorem Invariant.orbitCut (h : Invariant X) (j : ℕ) :
    Invariant (Construction.orbitCut X j) := by
  intro O σ τ hσ
  have he : τ ∈ orbitSet X j ↔ σ ∈ orbitSet X j := by
    unfold orbitSet
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun π => forall_congr' fun u => ?_
    let f := QFTInfra.Lattice.MaximalCorrelation.signedPermutation π (direction ∘ u)
    rw [h O (σ ∘ f) (τ ∘ f) (fun x => hσ (f x))]
  unfold Construction.orbitCut
  by_cases h0 : σ ∈ orbitSet X j
  · rw [Set.indicator_of_mem (he.mpr h0), Set.indicator_of_mem h0, h O σ τ hσ]
  · rw [Set.indicator_of_notMem (mt he.mp h0), Set.indicator_of_notMem h0]

theorem tendsto_centered_cut (hν : IsFreeBoundaryState betaChi ν)
    (hX : InBox ν r X) (hr : r ≤ s) (hc : (∫ σ, X σ ∂ν.toMeasure) = 0) :
    Tendsto (fun j => mirror ν (centered ν (orbitCut X j)) s) atTop (𝓝 (mirror ν X s)) := by
  have hm : Tendsto (fun j => ∫ σ, orbitCut X j σ ∂ν.toMeasure) atTop (𝓝 0) := by
    rw [← hc]
    exact tendsto_integral_of_dominated_convergence (fun σ => |X σ|)
      (fun j => (orbitCut_bounded hX.measurable j).1.aestronglyMeasurable)
      (hX.memLp.integrable (by norm_num)).abs
      (fun j => .of_forall fun σ => by rw [Real.norm_eq_abs]; exact (orbitCut_bound X j σ).1)
      (.of_forall fun σ => tendsto_const_nhds.congr' ((orbitCut_eventually X σ).mono fun _ hk => hk.symm))
  have hh := (((Shell.tendsto_mirror_cut hν hX.measurable hX.memLp s).pow 2).sub
    (hm.pow 2)).sqrt
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_sq (mirror_nonneg _ _ _)] at hh
  refine hh.congr fun j => ?_
  rw [← centered_square hν (inBox_bounded ν
    (orbitCut_bounded hX.measurable j) (orbitCut_dependsOn hX.dependsOn j)) hr,
    Real.sqrt_sq (mirror_nonneg _ _ _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
