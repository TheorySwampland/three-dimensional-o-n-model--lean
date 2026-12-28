module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# Vacuum readings and free predictions

The inner Gibbs kernels agree. In the vacuum reading the exterior
retains its full-lattice law. The maximizing sign is a bounded Borel
function of the one-site wall, even when the original observable
is merely measurable and has a mesh-dependent bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Construction
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s L : ℕ}
    {X H : Observable} {C a p : ℝ}

/-- First absolute moment after resampling the strict interior in the
full-lattice state. -/
def vacuum (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) (t : ℕ) : ℝ :=
  ∫ σ, |gibbsAverage (box (t - 1)) X σ| ∂ν.toMeasure

theorem vacuum_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) (t : ℕ) :
    0 ≤ vacuum ν X t := integral_nonneg fun _ => abs_nonneg _

private theorem shift_zero (σ : SpinConfiguration 2) : translate 0 σ = σ := by
  funext u
  simp [translate]

theorem pairing_wall (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hH : IsBoundedObservable H)
    (he : DependsOn H {u | u ∉ box (t - 1)}) :
    pairing ν X H = ∫ σ, gibbsAverage (box (t - 1)) X σ * H σ ∂ν.toMeasure := by
  have he' : DependsOn H {u | u - 0 ∉ box (t - 1)} := by simpa using he
  simpa only [pairing, shift_zero] using! integral_wall_mul hν 0 hX hH he'

theorem pairing_le_vacuum (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hH : IsBoundedObservable H)
    (he : DependsOn H {u | u ∉ box (t - 1)}) (hunit : ∀ σ, |H σ| ≤ 1) :
    |pairing ν X H| ≤ vacuum ν X t := by
  rw [pairing_wall hν hX hH he]
  have hu := hX.gibbsAverage (box (t - 1))
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hu.mul hH).integrable ν).abs (hu.integrable ν).abs ?_)
  intro σ
  simp only [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hunit σ)

/-- Transfer an arbitrary wall weight to a signed exterior observable. -/
theorem wall_witness (hν : IsFreeBoundaryState betaChi ν)
    (ht : 0 < t) (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site))
    (hH : IsBoundedObservable H) (he : DependsOn H (cubeWall t : Set Site)) :
    ∃ V : Observable, IsBoundedObservable V ∧ DependsOn V (cubeWall t : Set Site) ∧
      (∀ σ, |V σ| = |H σ|) ∧
      pairing ν X V = ∫ σ, |gibbsAverage (box (t - 1)) X σ| * H σ ∂ν.toMeasure := by
  let U := gibbsAverage (box (t - 1)) X
  let V : Observable := fun σ => if 0 ≤ U σ then H σ else -H σ
  have hu := hX.gibbsAverage (box (t - 1))
  have hsign (σ) : |V σ| = |H σ| := by dsimp only [V]; split <;> simp
  have hv : IsBoundedObservable V := by
    obtain ⟨D, hd⟩ := hH.2
    exact ⟨Measurable.ite (measurableSet_le measurable_const hu.1) hH.1 hH.1.neg,
      D, fun σ => (hsign σ).trans_le (hd σ)⟩
  have hdep : DependsOn V (cubeWall t : Set Site) := by
    intro σ τ hστ
    have h : U σ = U τ := wall_dependsOn ht hX.1 hx hστ
    simp only [V, h, he hστ]
  refine ⟨V, hv, hdep, hsign, ?_⟩
  have he' : DependsOn V {u | u ∉ box (t - 1)} :=
    hdep.mono fun _ hu => (Finset.mem_sdiff.mp hu).2
  rw [pairing_wall hν hX hv he']
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change U σ * V σ = |U σ| * H σ
  dsimp only [V]
  split
  · rw [abs_of_nonneg (by assumption)]
  · rw [abs_of_neg (by exact lt_of_not_ge (by assumption)), neg_mul, mul_neg]

theorem vacuum_witness (hν : IsFreeBoundaryState betaChi ν)
    (ht : 0 < t) (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site)) :
    ∃ V : Observable, IsBoundedObservable V ∧ DependsOn V (cubeWall t : Set Site) ∧
      (∀ σ, |V σ| = 1) ∧ pairing ν X V = vacuum ν X t := by
  have h : IsBoundedObservable (fun _ => 1) := .of_continuous continuous_const
  simpa only [abs_one, mul_one, vacuum] using!
    wall_witness hν ht hX hx h (fun _ _ _ => rfl)

theorem vacuum_mono (hν : IsFreeBoundaryState betaChi ν) (ht : 0 < t) (hts : t ≤ s)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box s : Set Site)) :
    vacuum ν X s ≤ vacuum ν X t := by
  obtain ⟨V, hv, hs, hu, he⟩ := vacuum_witness hν (ht.trans_le hts) hX hx
  rw [← he]
  refine (le_abs_self _).trans (pairing_le_vacuum hν hX hv (hs.mono ?_) fun σ => (hu σ).le)
  exact fun _ hw hm => (Finset.mem_sdiff.mp hw).2
    (Cut.box_subset (Nat.sub_le_sub_right hts 1) hm)

/-- A single exterior cut bounds the weighted vacuum reading. -/
theorem vacuum_weight (hν : IsFreeBoundaryState betaChi ν)
    (ht : 0 < t) (hs : 8 * t < s) (hcut : ExteriorWallBound ν q 0 t C)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site))
    (hH : IsBoundedObservable H) (he : DependsOn H (cubeWall s : Set Site)) :
    (∫ σ, |gibbsAverage (box (s - 1)) X σ| * H σ ∂ν.toMeasure) ≤
      C * prediction X t * ∫ σ, |H σ| ∂q.toMeasure := by
  obtain ⟨V, hv, hd, hw, hp⟩ := wall_witness hν (by omega : 0 < s)
    hX (dependsOn_box_mono (by omega : t ≤ s) hx) hH he
  have ho : DependsOn V {u | u - 0 ∉ box (8 * t)} := by
    refine hd.mono fun u hu => ?_
    simp only [sub_zero, Set.mem_ofPred_eq]
    exact fun hm => (Finset.mem_sdiff.mp hu).2 (Cut.box_subset (by omega) hm)
  rw [← hp]
  refine (le_abs_self _).trans ?_
  simpa only [pairing, shift_zero, hw] using! hcut.estimate hν ht hX hx hv ho


end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
