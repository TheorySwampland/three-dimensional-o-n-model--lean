module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Shift

/-! Two separated copies can be tested by an iterated
magnetic expectation. Each fixed outer test is bounded in
the other exterior space through the adjoint translation. -/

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

variable {X : ℕ → Pulse} {hQ : HasProducts Q}

theorem pulse_back (hi : Invariant Q) {A : Pulse} (ha : a ≤ 1) (hs : A.supported a) :
    (motion hi).toContinuousLinearMap.adjoint (A.value hQ) ∈ space Q (1/4) := by
  let L := (motion hi).toContinuousLinearMap.adjoint
  have hh := (closed Q (1/4)).preimage L.continuous
  suffices A.value hQ ∈ closure (L ⁻¹' (space Q (1/4) : Set (Magnetic Q))) by
    rwa [hh.closure_eq] at this
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨n,hn,_⟩ := A.cut hQ hδ
  exact ⟨_,adjoint_mem hi ha (A.annular hs n),by rwa [dist_eq_norm]⟩

variable (he : Estimate X hQ) (hv : Germ 1 v) (hn : ‖v‖ = 1)
    (hm : Tendsto (fun m => ⟪(X m).value hQ,v⟫_ℝ) atTop (𝓝 1))
include he hv hn hm

theorem shifted (hi : Invariant Q) (m : ℕ) (ha : a ≤ 1) (hs : (X m).supported a) :
    Tendsto (fun n => ⟪(X m).value hQ,motion hi ((X n).value hQ)⟫_ℝ)
      atTop (𝓝 ⟪(X m).value hQ,motion hi v⟫_ℝ) := by
  have hl := pair he hv hn hm (pulse_back (hQ := hQ) hi ha hs)
  simp only [ContinuousLinearMap.adjoint_inner_right,LinearIsometry.coe_toContinuousLinearMap] at hl
  simpa only [real_inner_comm ((X m).value hQ)] using hl

theorem transverse (hi : Invariant Q) (hx : Shrinks X) :
    Tendsto (fun m => limUnder atTop fun n =>
      ⟪(X m).value hQ,motion hi ((X n).value hQ)⟫_ℝ)
        atTop (𝓝 ⟪v,motion hi v⟫_ℝ) := by
  refine (pair he hv hn hm (motion_mem hi hv)).congr' ?_
  filter_upwards [hx 1 one_pos] with m h
  obtain ⟨a,_,ha,hs⟩ := h
  exact (shifted he hv hn hm hi m ha.le hs).limUnder_eq.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
