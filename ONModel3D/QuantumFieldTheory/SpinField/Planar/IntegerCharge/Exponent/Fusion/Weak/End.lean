module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup

/-! Products of radii and ratios of widely separated radii. The
second radius always tends to zero first in these constructions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Critical Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Estimate (Pair)
open Window (Bounded)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

namespace End

private theorem right_multiply {B : End} {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => r*t) B.F (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using B.zero.const_mul r,
    B.pos.mono fun _ ht => mul_pos hr ht⟩

def shift (A : End) (r : ℝ) (hr : 0 < r) : End where
  path := A.path.map (fun t => r*t)
  small := by rw [Ultrafilter.coe_map]; exact right_multiply (B := A) hr

def times (A B : End) : End where
  path := (join A.path B.path).map (fun x => x.1 * x.2)
  small := by
    rw [Ultrafilter.coe_map,coe_join]
    exact Tendsto.curry (f := fun x y => x*y) (A.pos.mono fun _ h => right_multiply (B := B) h)

def ratio (A B : End) : End where
  path := (join A.path B.path).map (fun x => x.2 / x.1)
  small := by
    rw [Ultrafilter.coe_map,coe_join]
    refine Tendsto.curry (f := fun x y => y/x) (A.pos.mono fun x h => ?_)
    simpa only [div_eq_inv_mul] using right_multiply (B := B) (inv_pos.mpr h)

theorem same (A B : End) (r : ℝ) (hr : 0 < r) :
    (A.shift r hr).ratio (B.shift r hr) = A.ratio B := by
  have he (x y : ℝ) : r*y/(r*x) = y/x := mul_div_mul_left _ _ hr.ne'
  have hpath : ((A.shift r hr).ratio (B.shift r hr)).path = (A.ratio B).path := by
    apply Ultrafilter.coe_injective
    ext s
    change (∀ᶠ x in A.F, ∀ᶠ y in B.F, r*y/(r*x) ∈ s) ↔
      ∀ᶠ x in A.F, ∀ᶠ y in B.F, y/x ∈ s
    simp only [he]
  exact (show Function.Injective End.path by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ (he : a = b)
    subst b
    rfl) hpath

end End

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
end
