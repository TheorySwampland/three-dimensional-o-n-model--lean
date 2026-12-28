module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Travel.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Travel.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster

/-!
# Clustering in the normalized chart for the joint reading

After extracting the two-source mean the centered bound tends to zero
at the square-root rate. The subtracted magnetic kernel transforms by
its own finite conformal law. No such law for the mixed word is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

open Motion

local notation "p₀" => basis 2

theorem cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hx : (Y (ρ x)).Degree 3) (hy : (Y (ρ y)).Degree 3) (l : Fin m → Fin 2)
    (ha : Motion.Admissible (basis 2) a) :
    ∃ w : Space, 1 < ‖w‖ ∧ ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ),
      |(s^Δ)^m * pull p₀ Δ (correl H ρ σ l x y) (fun i => w + s • a i) -
        weights p₀ Δ a * Free.product (H 2 ![ρ x,ρ y] ![0,PointSource.image (1/2)])
          K l (fromChart p₀ ∘ a)| ≤ C * Real.sqrt s := by
  obtain ⟨C,hC⟩ := Cluster.cost hν hS h ht hn hH hσ hx hy l ha
  refine ⟨Cluster.base, by rw [Cluster.base_norm]; norm_num, C, ?_⟩
  filter_upwards [eventually_mem_set.mpr self_mem_nhdsWithin, Cluster.group_range a, hC]
    with s hs hr hc
  change 0 < s at hs
  have hu i := Motion.range (Tier.basis_unit 2) (hr i)
  have hw : weights p₀ Δ (Cluster.group a s) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      fun i _ => Real.rpow_le_one_of_one_le_of_nonpos (hu i).2.1 (by linarith [h.lower])
  have he := Cluster.scaled h.primary l ha Cluster.base hs (fun i => (hu i).1)
    (H 2 ![ρ x,ρ y] ![0,PointSource.image (1/2)])
  rw [← he,pull,← mul_assoc,← mul_sub,mul_assoc,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (s^Δ)^m),abs_of_nonneg (weights_nonneg ..)]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hw)
    (by positivity : 0 ≤ (s^Δ)^m)).trans hc

theorem travel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hx : (Y (ρ x)).Degree 3) (hy : (Y (ρ y)).Degree 3) (l : Fin m → Fin 2)
    (ha : Motion.Admissible (basis 2) a)
    (hs : ∀ t s, 0 < s → (∀ i, 1 < ‖moved a t s i‖) →
      HasDerivAt (fun r => (r^Δ)^m * pull p₀ Δ (correl H ρ σ l x y) (moved a t r)) 0 s) :
    Motion.Travel p₀ Δ (correl H ρ σ l x y) a
      (weights p₀ Δ a * Free.product (H 2 ![ρ x,ρ y] ![0,PointSource.image (1/2)])
        K l (fromChart p₀ ∘ a)) :=
  ⟨packed hν hS h ht hn hH hσ hx hy l, hs, cluster hν hS h ht hn hH hσ hx hy l ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
