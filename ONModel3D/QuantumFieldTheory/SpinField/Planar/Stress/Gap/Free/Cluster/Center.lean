module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Price

/-!
# Centered group prediction at a remote wall

At ten times the enclosing radius the wall estimate for a centered
reading starts to yield a square root of the ratio. The constants are
independent of all three physical radii and of the point configuration.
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

open Mesh.Grid (centered)

variable {d R T U : ℝ} {b : Fin m → ι} {v : Config 2 m}

theorem size_ratio (hn : Tendsto n atTop atTop) (hR : 0 < R) (hT : 10*R < T) :
    ∀ᶠ j in atTop, 10*size n R j ≤ size n T j ∧
      Real.sqrt ((size n R j:ℝ) / size n T j) ≤ 2 * Real.sqrt (R/T) := by
  have hT' : 0 < T := by linarith
  have hr := PointSource.fraction_limit hn hR
  have hs := PointSource.fraction_limit hn hT'
  have hh := (hr.div hs hT'.ne').sqrt
  filter_upwards [(hr.const_mul 10).eventually_lt hs hT,
    hh.eventually_le_const (by linarith [Real.sqrt_pos_of_pos (div_pos hR hT')] :
      Real.sqrt (R/T) < 2 * Real.sqrt (R/T))] with j hj hk
  refine ⟨?_,?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    apply le_of_mul_le_mul_left _ (mesh (n j)).property
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]
    exact hj.le
  rw [Pi.div_apply, mul_div_mul_left _ _ (mesh (n j)).property.ne'] at hk
  exact hk

theorem center_price (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (Y : ι → PointSource n) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : Fin m → ι} {v : Config 2 m} {d R T U : ℝ},
      0 < d → 8*d < R → 10*R < T → (∀ i, ‖v i‖ < R/2) → Spaced v d → Price Y b d U →
        ∀ᶠ j in atTop,
          DependsOn (centered ν (word Y b v j)) (box (size n T j) : Set Site) ∧
          prediction (centered ν (word Y b v j)) (size n T j) ≤ C * Real.sqrt (R/T) * U := by
  obtain ⟨C,hC,hprice⟩ := word_price (Y := Y) ht hn
  obtain ⟨A,hA,hg⟩ := gain hν ht
  refine ⟨2*A*C^m, by positivity, ?_⟩
  intro b v d R T U hd hr hT hv hs hp
  have hR : 0 < R := by linarith
  filter_upwards [hprice hd hr hv hs hp, size_ratio hn hR hT, (fraction_grows hn hR).eventually hg]
    with j ⟨hb,hu⟩ ⟨hj,hk⟩ hgj
  have hm : size n R j ≤ size n T j := by omega
  refine ⟨centered_support ν (dependsOn_box_mono hm hb),
    (hgj _ hj _ (word_bounded ..) hb).trans ?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hk hA.le) hu
    (prediction_nonneg ..) (by positivity)).trans_eq (by ring)

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
