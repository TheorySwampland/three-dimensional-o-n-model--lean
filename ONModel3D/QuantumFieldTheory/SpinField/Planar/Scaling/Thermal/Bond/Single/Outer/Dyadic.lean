module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Limit

/-! The neighbor overlap is forced by the actual dyadic pulse.
There is no test of this overlap on two independent sequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B : ℝ} {v w : Magnetic Q} {F : Test}

variable {Δ d : ℝ} {hQ : HasProducts Q} {X : Pulse} (hs : Scales Q Δ)

theorem action_mem (hv : Germ 1 v) (s : Spacing) (hs' : 1 ≤ s.val) :
    action hs s v ∈ space Q (1/4) := by
  rw [← SetLike.mem_coe,← (closed Q (1/4)).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨F,hF,hh⟩ := hv.approx hδ
  have ht : 1/4 ≤ s.val * 1 / 4 := by linarith only [hs']
  refine ⟨_,mem (annular ht (resize_annular Δ s hF)),?_⟩
  rw [← action_probe hs,dist_eq_norm,← map_sub,LinearIsometry.norm_map]
  exact hh

theorem adjacent (he : Estimate (X.chain Δ d) hQ) (hv : Germ 1 v) (hn : ‖v‖ = 1)
    (hm : Tendsto (fun m => ⟪(X.chain Δ d m).value hQ,v⟫_ℝ) atTop (𝓝 1)) :
    ⟪v,action hs ⟨2,zero_lt_two⟩ v⟫_ℝ = (1/2:ℝ)^d := by
  have ht := pair he hv hn hm (action_mem hs hv ⟨2,zero_lt_two⟩ one_le_two)
  have hl := (hm.comp (tendsto_add_atTop_nat 1)).const_mul ((1/2:ℝ)^d)
  rw [mul_one] at hl
  refine tendsto_nhds_unique ht (hl.congr fun m => ?_)
  conv_rhs => rw [X.next hQ hs d m]
  rw [real_inner_smul_left,LinearIsometry.inner_map_map]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
