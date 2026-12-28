module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Passive.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Approximation

/-!
# A shrinking shell enclosing a colored insertion

The initial estimate and the controls at positive mirror heights
apply to bounded rows without a singlet assumption. The tensor
on the shell only needs a degree-three bound and the empty charge law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tower
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p t : ℝ}
    {n : ℕ → ℕ} {m k : ℕ} {ι : Type} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {κ : Fin 3 × Fin 3 → ι}
    {θ : ι → ι} {i : ι} {V : Point 2 → Point 2} {g : Point 2 → ℝ}
    {A : Point 2 → Tensor} {y : Config 2 m}

theorem bound_of_cross (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hθ : ∀ a j, (Y (θ a)).X j = Tower.flip ((Y a).X j))
    (hi : (Y i).Degree p) (hd : ∀ a, (Y (κ a)).Degree 3)
    (he : Charge.Empty H κ) (hV : ContDiff ℝ ∞ V) (hK : Killing V)
    (hv : ∀ q : ℝ, 0 < q → ∀ x, V (q • x) = q^k • V x) :
    ∃ B R : ℝ, Approximation ν n (p+1-k) B R
      (Flux.F Y i κ (Charge.weight V Visitor.cutoff) k) (Flux.outer n) := by
  let F := Flux.F Y i κ (Charge.weight V Visitor.cutoff) k
  have hA := (Charge.weight_continuous hV.continuous).continuousOn (s := Visitor.unitShell)
  obtain ⟨B,hB,hb⟩ := Flux.initial_wall ht hn hi hd hA k
  obtain ⟨D,R,_,hR,hprice⟩ := Flux.fixed_price_of_bounds (G := F) (p := p+1-k) hν ht hn hB
    (hb.mono fun _ h => h.mono fun _ hh => ⟨Flux.bounded ..,hh⟩)
  have hm := Flux.readsMirror hν hn hj hθ hA k i κ
  have heq := fun t h (ht : 0 < t) (hh : 8*t < h) =>
    congrArg Real.sqrt (he.cross hν hn hj hθ i hV hK hv ht hh ht hh)
  refine ⟨max B (D+1), R, hB.trans_le (le_max_left ..), hR, ?_, ?_, Flux.small n⟩
  · filter_upwards [hb, self_mem_nhdsWithin] with t hinit ht'
    have hp : 0 < t := ht'
    have hL := ((Flux.outer_limit hn hp).const_mul 2).eventually_const_le
      (by linarith : 16*t < 2*(16*t))
    have hh := hm.compact hp (hprice id tendsto_id _ hm) heq
    filter_upwards [hinit,hL,hh] with j hrow hr hheight
    refine ⟨Flux.bounded .., hrow.1, hrow.2.trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left ..)
        (Real.rpow_nonneg (mul_nonneg (mesh _).property.le (Nat.cast_nonneg _)) _)
    intro s hs hs'
    have hl := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hs)
      (mesh (n j)).property.le
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm] at hl
    exact (hheight s ⟨hr.trans hl,hs'⟩).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (mul_nonneg (mesh _).property.le (Nat.cast_nonneg _)) _))
  · filter_upwards [self_mem_nhdsWithin] with t ht'
    exact Flux.large hn ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive
end
