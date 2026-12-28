module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Travel.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Control

/-!
# Cancellation of the shrinking magnetic prices

The exterior pair is kept at a fixed radius. Each spin pays the inverse
power of the common shrinking scale. After multiplying by the dilation
factor the centered estimate supplies the remaining square-root gain.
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

namespace Cluster

open Motion

local notation "p₀" => basis 2

theorem gain_power {d s A : ℝ} (hd : 0 < d) (hs : 0 < s) (hA : 0 < A)
    (L U B Δ : ℝ) (m : ℕ) :
    (s^Δ)^m * (L * Real.sqrt ((A*s)/(1/1000)) * (U * (d*s)^(-Δ))^m * B) =
      L * Real.sqrt (A/(1/1000)) * (U*d^(-Δ))^m * B * Real.sqrt s := by
  have hc : (s^Δ)^m * (U * (d*s)^(-Δ))^m = (U*d^(-Δ))^m := by
    rw [← mul_pow, Real.mul_rpow hd.le hs.le, ← mul_assoc U,
      mul_left_comm, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero,mul_one]
  rw [show (A*s)/(1/1000) = A/(1/1000) * s by ring,Real.sqrt_mul (by positivity)]
  conv_rhs => rw [← hc]
  ring

theorem cov_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (ρ : E → ι) (x y : E) (l : Fin m → Fin 2) {s : ℝ}
    (hi : Function.Injective (innerWord a s)) :
    covariance H ![ρ x,ρ y] (σ ∘ l) outside (innerWord a s) =
      correl H ρ σ l x y (fromChart p₀ ∘ group a s) -
        Free.product (H 2 ![ρ x,ρ y] outside) K l (fromChart p₀ ∘ group a s) := by
  rw [covariance,outside, Insertion.Radial.append_two, Insertion.Radial.append_two,
    spin hν hS h hn hH hσ l hi]
  refine congrArg (· - H 2 ![ρ x,ρ y] outside * K m l (innerWord a s)) ?_
  exact Tower.Charge.Magnetic.reading_cast H (Nat.add_comm 2 m) _ _

theorem cost (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hx : (Y (ρ x)).Degree 3) (hy : (Y (ρ y)).Degree 3) (l : Fin m → Fin 2)
    (ha : Motion.Admissible (basis 2) a) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), (s^Δ)^m *
      |correl H ρ σ l x y (fromChart p₀ ∘ group a s) -
        Free.product (H 2 ![ρ x,ρ y] outside) K l (fromChart p₀ ∘ group a s)| ≤
        C * Real.sqrt s := by
  obtain ⟨L,_,hL⟩ := estimate hν ht hn hH m 2
  obtain ⟨U,_,hU⟩ := spin_price hν hS h ht hn hσ
  obtain ⟨d,A,hd,hA,hsize⟩ := inner_size ha.injective
  have hp (i) : ∃ p, (Y (![ρ x,ρ y] i)).Degree p := by
    fin_cases i
    · exact ⟨3,hx⟩
    exact ⟨3,hy⟩
  have he : (0:ℝ) < 1/1000 := by norm_num
  obtain ⟨B,_,hB⟩ := fixed_price ht hn hp he
  refine ⟨L * Real.sqrt (A/(1/1000)) * (U*d^(-Δ))^m * B,?_⟩
  filter_upwards [hsize,eventually_mem_set.mpr self_mem_nhdsWithin] with s ⟨hR,hv,hi⟩ hs
  change 0 < s at hs
  have hr : 8*(d*s) < A*s := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hA hs
  have hg := hL center (mul_pos hd hs) he hr hR hv exterior hi outside_spaced
    (hU l _ (mul_pos hd hs)) hB
  rw [cov_pair hν hS h hn hH hσ ρ x y l (hi.inj (mul_pos hd hs))] at hg
  exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (s^Δ)^m)).trans_eq
    (gain_power hd hs (by linarith : 0 < A) L U B Δ m)

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
