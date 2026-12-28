module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# Resampling before testing a magnetic report

One fixed interior radius suffices for all rows and all powers of a
table. The resampled weight has controlled products against the
exterior law. Its pairings with report observables are unchanged.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

/-- Uniform bounds and the exact pairing at the report window. -/
structure Screen (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : ℕ) (v : ℝ)
    (V : PointSource n) where
  P : ℕ → Observable
  bounded : ∀ k, IsBoundedObservable (P k)
  C : ℝ
  positive : 0 < C
  agrees : ∀ᶠ k in atTop, ∀ H, IsBoundedObservable H →
    DependsOn H (regionAt A v (n k) : Set Site) → pairing ν (P k) H = pairing ν (V.X k) H
  estimate : ∀ᶠ k in atTop, ∃ r q, Outside q r ∧
    (∀ x ∈ regionAt A v (n k), x ∉ box (8*r)) ∧
    ∀ H, IsBoundedObservable H → DependsOn H (regionAt A v (n k) : Set Site) →
      (∫ σ, |P k σ| * |H σ| ∂ν.toMeasure) ≤ C * ∫ σ, |H σ| ∂q.toMeasure

variable {V : PointSource n}

theorem exists_screen (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) {p : ℝ} (hp : V.Degree p) (A : ℕ) (hv : 0 < v) :
    Nonempty (Screen ν A v V) := by
  obtain ⟨B, hB, he⟩ := hp
  have hu : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u, hu, huv, hpred⟩ := (hu.and
    ((mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv) |> eventually_mem_set.mpr).and he)).exists
  let t (k : ℕ) := ⌊u * n k⌋₊
  have hg : Tendsto t atTop atTop := fraction_grows hn hu
  have hs (k : ℕ) : 8 * t k ≤ size v (n k) :=
    Nat.mul_le_mul (by decide) (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (le_of_lt huv) (Nat.cast_nonneg _)))
  have hd (k) (x) (hx : x ∈ regionAt A v (n k)) : x ∉ box (8 * t k) :=
    fun hm => (Finset.mem_sdiff.mp hx).2 (Cut.box_subset (hs k) hm)
  let P := fun k => gibbsAverage (box (t k - 1)) (V.X k)
  have hP (k) : IsBoundedObservable (P k) := (V.bounded k).gibbsAverage _
  obtain ⟨D, hD, hh⟩ := outside_control hν ht
  refine ⟨⟨P, hP, D * (B * u ^ (-p)), by positivity, ?_, ?_⟩⟩
  · refine Eventually.of_forall fun k H hH hdep => ?_
    symm
    apply pairing_wall hν (V.bounded k) hH (t := t k)
    exact hdep.mono fun x hx hm => hd k x hx (Cut.box_subset (by omega) hm)
  filter_upwards [hpred, V.support_fraction hu, hg.eventually (eventually_gt_atTop 0),
    hg.eventually hh] with k hk hk' htk hq
  obtain ⟨q, hcut, hout⟩ := hq
  refine ⟨t k, q, hout, hd k, fun H hH hdep => ?_⟩
  have hv' := wall_dependsOn htk (V.bounded k).1 (dependsOn_box_mono hk' (V.support k))
  have hs' : DependsOn H {x | x - 0 ∉ box (8 * t k)} := by
    simpa only [sub_zero] using (hdep.mono (show (regionAt A v (n k) : Set Site) ⊆
      {x | x ∉ box (8 * t k)} from fun x hx => hd k x hx))
  have hm := hcut (P k) H (hP k) hv' hH hs'
  have hz (σ : SpinConfiguration 2) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext x
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  simp only [hz] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hD.le)
    (integral_nonneg fun _ => abs_nonneg _))
  rw [prediction_wall (V.bounded k).1 (t k)] at hk
  exact hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
