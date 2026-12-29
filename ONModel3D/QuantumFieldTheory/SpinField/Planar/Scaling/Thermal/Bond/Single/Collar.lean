module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Unit

/-! The exterior projection of a shrinking magnetic pair belongs to the
unit shell. Closedness passes the same observation to a strong limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Collision (HasProducts)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {b Δ : ℝ} {F : Bond.Test}
variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Uniqueness.Realizes ν S f u Q) (hs : Scales Q Δ)
include hν hS hf h hs

variable {hQ : HasProducts Q} {v : Magnetic Q}

theorem pulse {X : Pulse} (hX : X.supported b) (hb : b < 1/8) :
    Germ 1 (Outer.predict (1/4) (X.value hQ)) := by
  apply mem.mp
  have hc := (closed Q 1).preimage (Outer.space Q (1/4)).starProjection.continuous
  change X.value hQ ∈ (Outer.space Q (1/4)).starProjection ⁻¹' (subspace Q 1 : Set (Magnetic Q))
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn,_⟩ := X.cut hQ hε
  refine ⟨probe Q (X.trim n),?_,by rwa [dist_eq_norm]⟩
  change Outer.predict (1/4) (probe Q (X.trim n)) ∈ subspace Q 1
  rw [equality hν hS hf h hs (X.annular hX n) hb]
  exact mem.mpr (germ _ _)

theorem limit {X : ℕ → Pulse} (hx : Shrinks X)
    (hl : Tendsto (fun m => Outer.predict (1/4) ((X m).value hQ)) atTop (𝓝 v)) :
    Germ 1 v := by
  apply mem.mp
  refine (closed Q 1).mem_of_tendsto hl ?_
  filter_upwards [hx (1/8) (by norm_num)] with m hm
  obtain ⟨_,_,hb,hx'⟩ := hm
  exact mem.mpr (pulse hν hS hf h hs hx' hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
end
