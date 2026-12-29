module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Adjunction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Extend

/-! A slice of at most four points acts on the magnetic Hilbert space.
A coarse unweighted bound constructs the action. Every admissible set
of leg weights then gives its own estimate for that same map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

variable {a : Sheet} {P : Slice s} {d : Fin P.n → ℝ} {b : Fin a.n → ℝ} {C : ℝ}

structure Profile (K : Kernel 2) (Δ : ℝ) : Prop where
  geometry : Geometry K Δ
  lower : 1/2 < Δ
  estimate : Estimate K Δ

namespace Profile

variable (r : Profile K Δ)

include r in
theorem exists_map (hC : 1 ≤ C) (hp : Ready Δ C P d) :
    ∃ T : Magnetic K Δ →L[ℝ] Magnetic K Δ, ‖T‖ ≤ price Δ C d ∧ Acts P T := by
  obtain ⟨T,hT,hv⟩ := extend (signed K Δ) (fun a => signed K Δ (P.push a)) (hp.price_pos hC)
    (signed_bound r.lower hC r.geometry r.estimate hp)
  exact compress (hp.price_pos hC) P T hT hv

def action (P : Slice s) (hn : P.n ≤ 4) : Action K Δ P :=
  Action.ofMap (r.exists_map (amount_one Δ P.q P.z) (ready_of_amount hn le_rfl)).choose_spec.2

include r in
theorem bound (A : Action K Δ P) (hC : 1 ≤ C) (hp : Ready Δ C P d) :
    ‖A.map‖ ≤ price Δ C d := by
  obtain ⟨_,hT,hA⟩ := r.exists_map hC hp
  exact (A.norm_le hA).trans hT

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
