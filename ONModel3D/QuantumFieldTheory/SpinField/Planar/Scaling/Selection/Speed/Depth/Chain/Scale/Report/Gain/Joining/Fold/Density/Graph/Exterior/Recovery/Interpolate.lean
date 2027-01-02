module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Encode
import Mathlib.Tactic.Positivity

/-! Use the fixed probe at a coefficient order to obtain the entire array at that order. The interpolated values at distinct time discounts agree after removing their weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Network Meet Resolve
open Word.Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {l : Filter ℕ} {w : ℕ → ℝ} {γ η C : ℝ}

set_option maxHeartbeats 1450000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1536

open Actual.Jet (basis)

abbrev Observation (X D E : Type) := X → D → ℤ → E

def Budget (γ : ℝ) (f : Observation X D E) (C : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → Rated γ (f x y) C

namespace Probe

variable (p : Probe X D n)

def project (f : Observation X D E) : Observation X D E :=
  fun x y t => p.evaluate (fun a b => f a b t) x y

def interpolate (γ : ℝ) (f : Observation X D E) :
    Coeff X (Both (D →L[ℝ] E)) n :=
  stack.compContinuousMultilinearMap (p.rebuild (fun x y => encode γ (f x y)))

theorem interpolate_matched (γ : ℝ) (f : Observation X D E) (x : Fin n → X) :
    matched (p.interpolate γ f x) := array_matched ..

theorem interpolate_read (hγ : 0 < γ) {f : Observation X D E}
    (h : Budget γ f C) (x : X) (y : D) (t : ℤ) :
    branch t (p.interpolate γ f (fun _ => x)) y = weight γ t • p.project f x y t := by
  change branch t (stack (p.rebuild (fun a b => encode γ (f a b)) (fun _ => x))) y = _
  rw [stack_read]
  change branch t (p.evaluate (fun a b => encode γ (f a b)) x y) = _
  rw [expand,project,expand,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,encode_read hγ (h _ (p.table.small i) _ (p.column.small j)),
    smul_comm (weight γ t),smul_comm (weight γ t)]

theorem contract_bound (S : (D →L[ℝ] E) →L[ℝ] V) (hS : ‖S‖ ≤ 1)
    (a : X → D → E) (ha : ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ‖a x y‖ ≤ C) :
    ‖S.compContinuousMultilinearMap (p.rebuild a)‖ ≤
      (∑ i, ∑ j, ‖p.entry (E := E) i j‖) * C :=
  (S.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_of_le_one_left (p.rebuild a).opNorm_nonneg hS).trans (p.rebuild_bound a ha))

set_option maxHeartbeats 3500000 in
theorem interpolate_bound (hγ : 0 < γ) {f : Observation X D E} (h : Budget γ f C) :
    ‖p.interpolate γ f‖ ≤ (∑ i, ∑ j, ‖p.entry (E := Both E) i j‖) * C :=
  p.contract_bound (E := Both E) (V := Both (D →L[ℝ] E)) stack stack_bound
    (fun a b => encode γ (f a b)) (fun x hx y hy => encode_bound hγ (h x hx y hy))

end Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
