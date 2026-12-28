module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import UniqueCFT.Conformal.Tube.Ordered

/-! The order-four test recovers the common factor on every pair.
Each higher test then compares ordinary separated magnetic moments
in the two physical units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter QFTInfra.Foundation
open FirstZero.Ball (Away)
open Equator.Rigid.Sparse (Agree)
open UniqueCFT.Tube (ordered_nonempty ordered_injective)
open Infrared (zoom)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C r : ℝ} {m : ℕ} {X : Config 2 (m+m)}

theorem Stable.product_eq (h : Stable P 2 r) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S) (hr : 0 < r) (hi : Function.Injective X) :
    product (zoom P (profile P) r) X = product P X := by
  have hp := (hg.orbit hη hc hC hS hP).strict.positive r hr
  have hd (x y : Point 2) (hx : x ≠ y) :
      pair P (r • x) (r • y) = profile P r * pair P x y := by
    have he : Interaction.radius (r • (x-y)) = r * Interaction.radius (x-y) :=
      Stress.Geometry.radius_smul hr.le _
    rw [pair_eq hS hP ((smul_right_injective _ hr.ne').ne hx),pair_eq hS hP hx,← smul_sub,he]
    exact h.multiplicative hS hg hη hc hC hP hr (Collision.radius_pos (sub_ne_zero.mpr hx))
  obtain ⟨_,_,_,ha⟩ := hP
  have hb := ha.dilate hS hg hη hc hr hp
  refine Finset.prod_congr rfl fun i _ => ?_
  exact mul_left_cancel₀ hp.ne' ((pair_scale ha hS hr hp hb (different hi i)).symm.trans
    (hd _ _ (different hi i)))

theorem Stable.agree (h : Stable P m r) (h₂ : Stable P 2 r) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S) (hr : 0 < r) :
    Agree (Equator.Magnetic.kernel P) (Equator.Magnetic.kernel (zoom P (profile P) r)) (m+m) := by
  have hp := (hg.orbit hη hc hC hS hP).strict.positive
  have hQ := hg.zoom_mem hη hc hC hS hP hr
  obtain ⟨_,_,_,_,hk⟩ := Sparse.reconstructs hS hP
  obtain ⟨_,_,_,_,hl⟩ := Sparse.reconstructs hS hQ
  have hd {Y : Config 2 (m+m)} (hy : Function.Injective Y) :=
    h₂.product_eq hS hg hη hc hC hP hr hy
  obtain ⟨b,a,z,ha⟩ := hP
  have hP : P ∈ family S := ⟨_,_,_,ha⟩
  have hb := ha.dilate hS hg hη hc hr (hp r hr)
  have he : Sparse.Read (Equator.Magnetic.kernel P)
      (Equator.Magnetic.kernel (zoom P (profile P) r)) m 1 := by
    let W := {Y : Config 2 (m+m) | Function.Injective Y ∧ Away Y}
    obtain ⟨y,hy⟩ := ordered_nonempty (m+m)
    have hi := ordered_injective hy
    have hw : Away y := fun i e => (hy i).1.ne' (congrFun e 0)
    refine ⟨W,⟨fun _ hz => hz.1,y,hi,?_⟩,?_⟩
    · filter_upwards [(UniqueCFT.isOpen_distinct_config _).eventually_mem hi,
        Equator.Rigid.Reflect.near hw] with y' hi' hw'
      exact subset_closure (show y' ∈ W from ⟨hi',hw'⟩)
    intro Y hY
    have hu := (h Y hY.1 hY.2).symm.trans (ratio_scale ha hS hr (hp r hr) hb hY.1)
    rw [ratio,ratio,hd hY.1] at hu
    rw [channel_eq,channel_eq,one_mul]
    exact (div_left_inj₀ (positive hS hP hp hY.1).ne').mp hu
  have hm := he.multiple hk hl (Sparse.tracks hS ha) (Sparse.tracks hS hb)
  exact fun l x hx => (hm l x hx).trans (one_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
