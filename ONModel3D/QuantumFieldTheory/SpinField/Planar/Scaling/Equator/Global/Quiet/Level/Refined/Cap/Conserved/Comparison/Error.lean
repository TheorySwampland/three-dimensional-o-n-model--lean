module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Slice

/-! The finite and reflected replacements have the same error exponent
when the highest energy and the spin are arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space Eigen Band Lowest BoundedOrbit flow)
open Stress.Multiple.Expansion.Window
open Stress.Visible.Spin (Family)
open scoped Topology InnerProductSpace

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {K : Kernel 2} {μ : FieldLaw 2} {Δ p d : ℝ}
    {A : Table ι} {B : Table κ} {C : Table τ} {r : Spacing}
    {x y : Point 2}
local notation "G₀" => magneticExtension K
variable {u v : Space (magneticExtension K) Δ}

open Stress.Multiple.Expansion.Window.Table

theorem finite_error (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p)
    (ha : Packet A G₀ Δ p d v) (hb : B.valid) (hd : C.valid)
    (hr : r.val ≤ 1/32) (h : Separated x y) :
    |triple μ Δ r A B C x y - scale d (width enlarge r) * finite G₀ Δ r v B C x y| ≤
      r.val^(p-9) * finiteCost μ G₀ Δ p A v B C := by
  rw [triple_finite hl.moments hl.law hl.represents hl.conformal ha.valid hb hd hr h,
    finite,← real_inner_smul_right,smul_comm (scale d _),← inner_sub_right,real_inner_comm]
  exact replacement r p (ha.center hl hp hr x) (outer_pair_norm hl hb hd hr h)

theorem outer_error (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p)
    (ha : A.valid) (hb : B.valid) (hd : Packet C G₀ Δ p d v)
    (hr : r.val ≤ 1) (hab : ((A.approx Δ r x).join (B.approx Δ r y)).valid) :
    |triple μ Δ r A B C x y - scale d r * infinity G₀ Δ r A B v x y| ≤
      r.val^(p-9) * farCost μ G₀ Δ A B C v := by
  rw [triple_infinity hl.moments hl.represents hl.conformal hd.valid hr hab,
    infinity,infinity,← real_inner_smul_left,← inner_sub_left]
  exact replacement r p (hd.radial hl hp hr) (inner_pair_norm hl ha hb hab)

theorem left (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p)
    (ha : Packet A G₀ Δ p 3 u) (hb : B.valid) (hd : Packet C G₀ Δ p d v)
    (hr : r.val ≤ 1/32) (hx : x ∈ ringRegion) :
    |scale d r * slice G₀ Δ r A B v x - finite G₀ Δ r u B C x 0| ≤
      r.val^(p-9) * (farCost μ G₀ Δ A B C v + finiteCost μ G₀ Δ p A u B C) := by
  rw [mul_add]
  have ho := outer_error hl hp ha.valid hb hd (small_le hr)
    (ringRegion_valid ha.valid hb Δ hr hx)
  rw [abs_sub_comm] at ho
  exact (abs_sub_le _ (triple μ Δ r A B C x 0) _).trans
    (add_le_add ho (Table.finite_error hl hp ha.three hb hd.valid hr (ringRegion_separated hx)))

theorem right (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p)
    (ha : A.valid) (hb : Packet B G₀ Δ p d u) (hd : Packet C G₀ Δ p d v)
    (hv : Lowest v) (hr : r.val ≤ 1/32) (hx : x ∈ ringRegion) :
    |scale d r * slice G₀ Δ r A B v x -
      scale d (width enlarge r) * finite G₀ Δ r u A C (-x) 0| ≤
      r.val^(p-9) * (farCost μ G₀ Δ A B C v + finiteCost μ G₀ Δ p B u A C) := by
  rw [slice_shift hl.conformal hv hr ha hb.valid hx,mul_add]
  have ho := outer_error hl hp ha hb.valid hd (small_le hr)
    (ringRegion_valid' ha hb.valid Δ hr hx)
  rw [abs_sub_comm,triple_comm] at ho
  exact (abs_sub_le _ (triple μ Δ r B A C (-x) 0) _).trans
    (add_le_add ho (finite_error hl hp hb ha hd.valid hr (ringRegion_separated (ringRegion_neg hx))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
