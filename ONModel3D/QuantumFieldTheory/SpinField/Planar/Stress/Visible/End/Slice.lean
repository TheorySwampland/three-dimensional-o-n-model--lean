module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Shift

/-! The two axial slices of the annulus. The primary pairing at
infinity agrees exactly on the two slices. Each finite insertion
approximates that common pairing with a uniform power of the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ}
    {x y : Point 2} {r : Spacing}

open Insertion.Radial (Space BoundedOrbit Band Lowest)

namespace Table

variable {A : Table ι} {B : Table κ} {C : Table τ}
    {v : Space (magneticExtension K) Δ}

def ringRegion : Set (Point 2) := {x | 1/8 < radius x ∧ radius x < 1/4}

theorem ringRegion_neg {x : Point 2} (hx : x ∈ ringRegion) : -x ∈ ringRegion := by
  simpa only [ringRegion, Set.mem_ofPred_eq, Geometry.radius_neg] using hx

theorem ringRegion_separated {x : Point 2} (hx : x ∈ ringRegion) : Separated x 0 :=
  ⟨by linarith [hx.2], by simp [radius], by simpa only [sub_zero] using hx.1⟩

omit [Fintype ι] [Fintype κ] in
theorem ringRegion_valid (ha : A.valid) (hb : B.valid) (Δ : ℝ)
    (hr : r.val ≤ 1/32) (hx : x ∈ ringRegion) :
    ((A.approx Δ r x).join (B.approx Δ r 0)).valid :=
  ha.pair_valid hb Δ hr (ringRegion_separated hx) (Or.inr (by linarith [hx.1])) (Or.inl rfl)

omit [Fintype ι] [Fintype κ] in
theorem ringRegion_valid' (ha : A.valid) (hb : B.valid) (Δ : ℝ)
    (hr : r.val ≤ 1/32) (hx : x ∈ ringRegion) :
    ((A.approx Δ r 0).join (B.approx Δ r (-x))).valid :=
  ha.pair_valid hb Δ hr (ringRegion_separated (ringRegion_neg hx)).symm
    (Or.inl rfl) (Or.inr (by rw [Geometry.radius_neg]; linarith [hx.1]))

def slice (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (r : Spacing)
    (A : Table ι) (B : Table κ) (v : Space G Δ) (x : Point 2) : ℝ :=
  infinity G Δ r A B v x 0

theorem slice_shift (hc : G.IsConformal (fun _ => Δ)) {u : Space G Δ}
    (hu : Lowest u) (hr : r.val ≤ 1/32) (ha : A.valid) (hb : B.valid) (hx : x ∈ ringRegion) :
    slice G Δ r A B u x = infinity G Δ r A B u 0 (-x) :=
  infinity_shift hc hu hr ha hb hx.1 hx.2

variable {u : Space (magneticExtension K) Δ}

theorem left_error (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p)
    (ha : A.Represents (magneticExtension K) Δ p u) (hb : B.valid)
    (hd : C.Represents (magneticExtension K) Δ p v)
    (hr : r.val ≤ 1/32) (hx : x ∈ ringRegion) :
    |slice (magneticExtension K) Δ r A B v x - finite (magneticExtension K) Δ r u B C x 0| ≤
      r.val ^ (p-9) * (farCost μ (magneticExtension K) Δ A B C v +
        finiteCost μ (magneticExtension K) Δ p A u B C) := by
  rw [mul_add]
  have hi := infinity_error hl hp ha.valid hb hd (small_le hr)
    (ringRegion_valid ha.valid hb Δ hr hx)
  rw [abs_sub_comm] at hi
  exact (abs_sub_le _ (triple μ Δ r A B C x 0) _).trans
    (add_le_add hi (finite_error hl hp ha hb hd.valid hr (ringRegion_separated hx)))

theorem right_error (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p)
    (ha : A.valid) (hb : B.Represents (magneticExtension K) Δ p u)
    (hd : C.Represents (magneticExtension K) Δ p v) (hv : Lowest v)
    (hr : r.val ≤ 1/32) (hx : x ∈ ringRegion) :
    |slice (magneticExtension K) Δ r A B v x -
      finite (magneticExtension K) Δ r u A C (-x) 0| ≤
      r.val ^ (p-9) * (farCost μ (magneticExtension K) Δ A B C v +
        finiteCost μ (magneticExtension K) Δ p B u A C) := by
  rw [slice_shift hl.conformal hv hr ha hb.valid hx, mul_add]
  have hi := infinity_error hl hp ha hb.valid hd (small_le hr)
    (ringRegion_valid' ha hb.valid Δ hr hx)
  rw [abs_sub_comm] at hi
  exact (abs_sub_le _ (triple μ Δ r A B C 0 (-x)) _).trans
    (add_le_add hi (second_error hl hp ha hb hd.valid hr
      (ringRegion_separated (ringRegion_neg hx)).symm))

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
