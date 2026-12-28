module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Conformal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interval
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Result

/-! The charge-two history on dyadic boxes supplies both the strict
dimension margins and the non-Gaussian test for every cluster law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open Critical Critical.Interaction NonGaussian MeasureTheory Orbit
open FirstZero.Ball QFTInfra.Foundation QFTInfra.WightmanAxiom

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m : FieldLaw 2 → ℝ} {b : ℝ → ℝ} {t₀ δ A : ℝ}

namespace Global

/-- The dimension margin is common to the entire cluster set.
The actual dimension may still vary from law to law. -/
theorem interval (h : Global (clusterLaws ν S p) (timeAct p) m b t₀)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hg : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) δ A (2 ^ j)) :
    ∃ η > (0 : ℝ), ∀ P ∈ clusterLaws ν S p,
      1 / 2 + η ≤ Law.dimension p P ∧ Law.dimension p P ≤ 3 / 4 - η ∧
      HasNonGaussianMarginal P ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
        fourthCumulant P e f < 0 := by
  obtain ⟨η, B, C, hη, _, hB, hC, hlo, hhi⟩ :=
    Record.Axis.both_of_charge_history hν hδ hA hg
  obtain ⟨c, hc, hb⟩ := Charge.regular_gap hν hδ hA (Dipole.fixed_leg_bound hν)
    (Dipole.across_bound hν) (Encounter.encounter_bound hν hδ hA)
  have ht := tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  refine ⟨η / 2, half_pos hη, fun P hP => ?_⟩
  obtain ⟨hl, hu⟩ := Law.dimension_strict_of_growth hν hS hp (η := η)
    ⟨B, hB, hlo⟩ ⟨C, hC, hhi⟩ (μ := P) (h.stationary ▸ hP)
  exact ⟨hl, hu, h.strict_of_dyadic_gap hν hS hp hP hc (hg.mp (ht.eventually hb))⟩

/-- Joint reconstruction and all separated magnetic kernels use the
field on the given cluster set. A local real inversion test is needed
only at fixed laws. -/
theorem magnetic (h : Global (clusterLaws ν S p) (timeAct p) m b t₀)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hg : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) δ A (2 ^ j))
    (hinv : ∀ P ∈ fixed (clusterLaws ν S p) (timeAct p),
      ∃ (T : RealTest →ₗ[ℝ] RealTest) (V : Set (Point 2)), Acts (Law.dimension p P) T ∧
        IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧
        ∀ {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest),
          (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V) →
          RealWord P l f = RealWord P l (T ∘ f)) :
    ∃ η > (0 : ℝ), ∀ P ∈ clusterLaws ν S p,
      1 / 2 + η ≤ Law.dimension p P ∧ Law.dimension p P ≤ 3 / 4 - η ∧
      IsNondegenerate P ∧ HasNonGaussianMarginal P ∧ OrthogonalLaw P ∧
      (∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
        fourthCumulant P e f < 0) ∧
      Scales P (Law.dimension p P) ∧ Conformal (Magnetic.kernel P) (Law.dimension p P) ∧
      Analytic (Magnetic.kernel P) ∧
      ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
        Reconstructs P M W ∧ RepresentsSeparated M (Magnetic.kernel P) := by
  obtain ⟨η, hη, hi⟩ := h.interval hν hS hp hδ hA hg
  refine ⟨η, hη, fun P hP => ?_⟩
  obtain ⟨hl, hu, hng, hs⟩ := hi P hP
  obtain ⟨T, V, ht, ho, hn, hz, he⟩ := hinv P (h.stationary ▸ hP)
  obtain ⟨M, W, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hP
  refine ⟨hl, hu, (cluster_unit hν hS hp hP).1, hng, ?_, hs, h.scales hν hS hp hP,
    h.conformal_of_local hν hS hp hP ht ho hn hz he, ha, M, W, hr, hk⟩
  obtain ⟨a, _, hv⟩ := hP
  exact Collision.orthogonal_of_tendsto hv (fun j => Collision.orthogonal_law hν hS _ (a j))

end Global

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
