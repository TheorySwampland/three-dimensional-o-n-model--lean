module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reference.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Difference

/-! The measured cluster is conformal in the original probe unit.
Convergence of a response indexed by the sum of the two dyadic
times suffices for a strong limit of the predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Equator.Rigid (Measured Growth normalizer normalizedLaw)
open Equator.Law (dimension)
open Planar.Recovery.Layer.Match.Sphere (conformal_map)

theorem conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f) :
    Stress.ConformalLaw Q (dimension f Q) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have he : IsPositiveMultiple (normalizedLaw Q) Q :=
    ⟨normalizer Q (hg.unit hν hS hf hQ),rfl⟩
  obtain ⟨c,hc⟩ := he.symm
  have hp := (hg.allOrders hν hS hf hQ (hw.primary hν hS hf hQ).2.2).1
  exact (congrArg (fun μ => Stress.ConformalLaw μ (dimension f Q)) hc).mpr
    (conformal_map hp c.val)

theorem strong {v : ℕ → Magnetic Q} {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 1))
    (h : ∀ m n k : ℕ, m+n = k+4 → ⟪v m,v n⟫_ℝ = g k) :
    ∃ w, Tendsto v atTop (𝓝 w) ∧ ‖w‖ = 1 := by
  let l := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)
  have ht : Tendsto (fun x : ℕ × ℕ => x.1+x.2-4) l atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(tendsto_fst (g := (atTop : Filter ℕ))).eventually
      (eventually_ge_atTop (n+4))] with x hx
    omega
  have hi : Tendsto (fun x : ℕ × ℕ => ⟪v x.1,v x.2⟫_ℝ) l (𝓝 1) := by
    refine (hg.comp ht).congr' ?_
    filter_upwards [(tendsto_fst (g := (atTop : Filter ℕ))).eventually
      (eventually_ge_atTop 4)] with x hx
    exact (h x.1 x.2 (x.1+x.2-4) (by omega)).symm
  obtain ⟨w,hw⟩ := cauchy_map_iff_exists_tendsto.mp
    (Stress.Insertion.Radial.Gram.cauchy_of_inner hi)
  have he : ⟪w,w⟫_ℝ = 1 := tendsto_nhds_unique
    ((hw.comp tendsto_fst).inner (𝕜 := ℝ) (hw.comp tendsto_snd)) hi
  rw [real_inner_self_eq_norm_sq] at he
  exact ⟨w,hw,(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
