module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.CrossEdge

/-! A fixed separating sphere suffices throughout the ring used
for the exchange of the two finite insertions. The larger separation
between the two centers leaves room for the original smearing windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Stress.Geometry
open Insertion.Wick (radius_comp)
open Insertion.Radial (inv_ne inv_radius)

variable {x y z : Point 2} {r : Spacing} {A : Table ι} {B : Table κ}

/-- The reciprocal radius of the fixed separating sphere. -/
def enlarge : Spacing := ⟨32, by norm_num⟩

/-- Only a lower bound on the separation is needed for the norm estimates. -/
structure Separated (x y : Point 2) : Prop where
  left : radius x < 1 / 2
  right : radius y < 1 / 2
  gap : 1 / 8 < radius (x-y)

def punctured (x : Point 2) (r : Spacing) : Set (Point 2) :=
  {z | z ≠ x ∧ radius (z-x) < r.val}

def exterior : Set (Point 2) := {z | 1 < radius z}

theorem enlarge_le (hr : r.val ≤ 1/32) : enlarge.val * r.val ≤ 1 := by
  change 32 * r.val ≤ 1
  linarith

theorem small_le (hr : r.val ≤ 1/32) : r.val ≤ 1 := by linarith

theorem radius_flip (x y : Point 2) : radius (x-y) = radius (y-x) := by
  rw [← radius_neg (x-y), neg_sub]

theorem Separated.symm (h : Separated x y) : Separated y x :=
  ⟨h.right, h.left, (radius_flip x y) ▸ h.gap⟩

theorem punctured_inside (hr : r.val ≤ 1/32) (hx : radius x < 1/2)
    (hz : z ∈ punctured x r) : radius z < 1 := by
  have ht := radius_comp z x
  linarith [hz.2]

theorem punctured_away (hx : x = 0 ∨ r.val ≤ radius x) (hz : z ∈ punctured x r) : z ≠ 0 := by
  rcases hx with rfl | hx
  · exact hz.1
  intro he
  have ht := hz.2
  rw [he, zero_sub, radius_neg] at ht
  exact hx.not_gt ht

theorem Separated.far (h : Separated x y) (hr : r.val ≤ 1/32)
    (hz : z ∈ punctured y r ∪ exterior) : 1 < enlarge.val * radius (z-x) := by
  change 1 < 32 * radius (z-x)
  rcases hz with hz | hz
  · have ht := radius_comp (x-y) (z-y)
    rw [sub_sub_sub_cancel_right, radius_flip x z] at ht
    linarith [hz.2, h.gap]
  · have ht := radius_comp z x
    change 1 < radius z at hz
    linarith [h.left]

theorem Separated.disjoint (h : Separated x y) (hr : r.val ≤ 1/32) :
    Disjoint (punctured x r) (punctured y r) := by
  refine Set.disjoint_left.mpr fun z hx hy => ?_
  have ht := h.far hr (Or.inl hy)
  exact (not_lt.mpr (enlarge_le hr)) (ht.trans
    (mul_lt_mul_of_pos_left hx.2 enlarge.property))

namespace Table

theorem valid.punctured (ha : A.valid) (Δ : ℝ) (r : Spacing) (x : Point 2) :
    (A.approx Δ r x).InRegion (Window.punctured x r) := by
  refine ((ha.region.place Δ r x).mul _).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨?_, ?_⟩
  · intro he
    exact hy.1 ((Dilation.space r).injective (by
      rw [map_zero]
      exact add_eq_right.mp he))
  · rw [add_sub_cancel_right, radius_smul r.property.le]
    exact mul_lt_of_lt_one_right r.property hy.2

theorem valid.origin (ha : A.valid) (Δ : ℝ) (hr : r.val ≤ 1) :
    (A.approx Δ r 0).valid := by
  refine (ha.punctured Δ r 0).valid fun z hz => ⟨hz.1, ?_⟩
  simpa only [sub_zero] using hz.2.trans_le hr

theorem valid.infinity (ha : A.valid) (Δ : ℝ) (hr : r.val ≤ 1) :
    ((A.approx Δ r 0).invert Δ).InRegion exterior := by
  refine ((ha.origin Δ hr).region.invert (fun h => h.1 rfl) Δ).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  change 1 < radius (inversion z)
  rw [inv_radius hz.1]
  exact (one_lt_inv₀ (radius_pos hz.1)).mpr hz.2

theorem valid.pair (ha : A.valid) (hb : B.valid) (Δ : ℝ) (hr : r.val ≤ 1/32)
    (h : Separated x y) :
    ((A.approx Δ r x).join (B.approx Δ r y)).InRegion {z | radius z < 1} := by
  refine ((ha.punctured Δ r x).join (hb.punctured Δ r y) (h.disjoint hr)).mono ?_
  rintro z (hz | hz)
  · exact punctured_inside hr h.left hz
  · exact punctured_inside hr h.right hz

theorem valid.pair_valid (ha : A.valid) (hb : B.valid) (Δ : ℝ) (hr : r.val ≤ 1/32)
    (h : Separated x y) (hx : x = 0 ∨ r.val ≤ radius x) (hy : y = 0 ∨ r.val ≤ radius y) :
    ((A.approx Δ r x).join (B.approx Δ r y)).valid := by
  refine ((ha.punctured Δ r x).join (hb.punctured Δ r y) (h.disjoint hr)).valid ?_
  rintro z (hz | hz)
  · exact ⟨punctured_away hx hz, punctured_inside hr h.left hz⟩
  · exact ⟨punctured_away hy hz, punctured_inside hr h.right hz⟩

theorem valid.outer (ha : A.valid) (hb : B.valid) (Δ : ℝ) (hr : r.val ≤ 1/32)
    (h : Separated x y) :
    (((A.approx Δ r y).join ((B.approx Δ r 0).invert Δ)).center Δ enlarge x).InRegion
      exterior := by
  have hd : Disjoint (Window.punctured y r) exterior :=
    Set.disjoint_left.mpr fun _ hu hv => (punctured_inside hr h.right hu).not_gt hv
  have hj := (ha.punctured Δ r y).join (hb.infinity Δ (small_le hr)) hd
  refine (hj.place Δ enlarge (-(enlarge.val • x))).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  change 1 < radius (enlarge.val • z + -(enlarge.val • x))
  rw [← sub_eq_add_neg, ← smul_sub, radius_smul enlarge.property.le]
  exact h.far hr hz

private theorem origin_outside : 0 ∉ exterior := by simp [exterior, radius]

theorem InRegion.exterior_good (ha : A.InRegion exterior) : A.good :=
  ha.good origin_outside

theorem InRegion.exterior_valid (ha : A.InRegion exterior) (Δ : ℝ) : (A.invert Δ).valid := by
  refine (ha.invert origin_outside Δ).valid ?_
  rintro _ ⟨z, hz, rfl⟩
  have hn : z ≠ 0 := fun he => origin_outside (he ▸ hz)
  refine ⟨inv_ne hn, ?_⟩
  rw [inv_radius hn]
  exact inv_lt_one_of_one_lt₀ hz

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
