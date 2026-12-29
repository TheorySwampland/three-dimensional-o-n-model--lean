module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Layers.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Record
import Mathlib.Tactic.Linarith

/-! Each discarded layer is read from two bounded regions separated
from the translated plane by the strict sensor radius. The two
regional records are joined after reading the individual sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Filter MeasureTheory Reference Meet.Reading QFTInfra.Foundation
open Equator.Rigid (normalizedLaw)
open LocalTest (regular)
open Annulus (move move_add move_info move_preserving)
open Annulus.Symmetry.Physical.Translation (shift)
open Recovery.Smooth.Exterior (core information)
open Recovery.Strong.Magnetic (info evaluate)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Classical

def stripBelow (a R : ℝ) : Set (Point 2) := {x | x 0 ≤ -a ∧ radius x ≤ R}

theorem midshift_axis : midshift 0 = -(1/2:ℝ) := Pi.single_eq_same _ _

private theorem mirror_radius (x : Point 2) : radius (Collision.Mirror.point 0 x) = radius x := by
  unfold radius
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Collision.Mirror.point_apply]
  by_cases h : j = 0 <;> simp [h]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "D" n => stripBelow (1/2-v.a) (4*(1+(n:ℝ)))
local notation "R" n => Collision.Mirror.point 0 '' D n

private theorem cell_read (i : Site) (b : A) :
    Measurable[info (Metric.closedBall (embed i) v.a)] (fun ω => (v.W.sensor.read ω i).mass b) := by
  have h : @Measurable (Field 2) (Field 2) (info (Metric.closedBall (embed i) v.a))
      (information (core v.a)) (fun ω => ω.comp (Reference.translate i)) := by
    unfold information
    apply measurable_comap_iff.mpr
    let _ : MeasurableSpace (Field 2) := info (Metric.closedBall (embed i) v.a)
    refine Measurable.of_eval fun f => ?_
    have hs : tsupport ⇑(Reference.translate i f.val) ⊆ Metric.closedBall (embed i) v.a := by
      refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall,dist_eq_norm]
      by_contra hn
      exact hy (f.property (y-embed i) hn)
    exact evaluate ((isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hs) hs
  exact (v.actual.inside b).comp h

private theorem cell_radius {n : ℕ} {i : Site} (hi : i ∈ box n) {j : ℤ}
    (hj : |j| ≤ (n:ℤ)) {x : Point 2}
    (hx : x - (embed (site j 0) + midshift) ∈ Metric.closedBall (embed i) v.a) :
    radius x ≤ 4*(1+(n:ℝ)) := by
  let u := embed (site j 0) + midshift
  have he : ‖midshift‖ = (1/2:ℝ) := by rw [midshift,Pi.norm_single,Real.norm_eq_abs]; norm_num
  have hj' : ‖embed (site j 0)‖ ≤ (n:ℝ) := by
    rw [embed_norm,site_norm,norm_zero,max_eq_left (norm_nonneg j),Int.norm_eq_abs]
    exact_mod_cast hj
  have hu : ‖u‖ ≤ (n:ℝ)+1/2 := by
    unfold u
    exact (norm_add_le ..).trans (add_le_add hj' he.le)
  have hi' : ‖embed i‖ ≤ (n:ℝ) := (embed_norm i).trans_le (Critical.mem_box_norm.mp hi)
  have hx' : ‖x-u-embed i‖ ≤ v.a := by
    rwa [Metric.mem_closedBall,dist_eq_norm] at hx
  have hb := (norm_le_norm_sub_add x u).trans
    (add_le_add (norm_le_norm_sub_add (x-u) (embed i)) hu)
  have hr : radius x ≤ 2*‖x‖ := (Stress.Geometry.interaction_radius x) ▸ Collision.Ring.radius_le_two_norm x
  linarith only [hb,hi',hx',hr,v.actual.narrow]

private theorem cell_side {n : ℕ} {i : Site} (hi : i ∈ box n) {j : ℤ} (hj : |j| ≤ (n:ℤ)) :
    (∀ x, x - (embed (site j 0) + midshift) ∈ Metric.closedBall (embed i) v.a → x ∈ D n) ∨
      (∀ x, x - (embed (site j 0) + midshift) ∈ Metric.closedBall (embed i) v.a → x ∈ R n) := by
  have haxis {x : Point 2}
      (hx : x - (embed (site j 0)+midshift) ∈ Metric.closedBall (embed i) v.a) :
      |x 0-((j:ℝ)-1/2)-(i 0:ℝ)| ≤ v.a := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hx
    have h := (norm_le_pi_norm _ 0).trans hx
    rw [Real.norm_eq_abs,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,midshift_axis] at h
    change |x 0-((j:ℝ)+ -(1/2:ℝ))-(i 0:ℝ)| ≤ v.a at h
    rwa [← sub_eq_add_neg (j:ℝ)] at h
  rcases le_or_gt (j+i 0) 0 with h|h
  · left
    intro x hx
    have hc : (j:ℝ)+(i 0:ℝ) ≤ 0 := by exact_mod_cast h
    exact ⟨by linarith only [(abs_le.mp (haxis hx)).2,hc],cell_radius v hi hj hx⟩
  · right
    intro x hx
    have hc : (1:ℝ) ≤ (j:ℝ)+(i 0:ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr h)
    refine ⟨Collision.Mirror.point 0 x,⟨?_,?_⟩,Collision.Mirror.point_involutive _ _⟩
    · have hm : Collision.Mirror.point 0 x 0 = -(x 0) := by simp [Collision.Mirror.point_apply]
      change Collision.Mirror.point 0 x 0 ≤ -(1/2-v.a)
      rw [hm]
      linarith only [(abs_le.mp (haxis hx)).1,hc]
    · rw [mirror_radius]
      exact cell_radius v hi hj hx

private theorem centered_piece_read (F : regular v.fixed) (n : ℕ) (j : ℤ)
    (hj : |j| ≤ (n:ℤ)) :
    AEStronglyMeasurable[info (D n) ⊔ info (R n)]
      (shift v.system midshift (lift v (atSite v (piece F n) j 0).val)) μ := by
  obtain ⟨f,hf⟩ := v.representative _ (piece_local F n)
  let u := embed (site j 0)+midshift
  have hcell (i : ↥(box n)) (b : A) :
      Measurable[info (D n) ⊔ info (R n)] (fun ω => (v.W.sensor.read (move u ω) i).mass b) := by
    rcases cell_side v i.property hj with ht|ht
    · exact ((cell_read v i b).comp (move_info u ht)).mono le_sup_left le_rfl
    · exact ((cell_read v i b).comp (move_info u ht)).mono le_sup_right le_rfl
  have hmean : Measurable[info (D n) ⊔ info (R n)] (mean v.W n f ∘ move u) := by
    have he : mean v.W n f ∘ move u = fun ω : Field 2 => ∑ b : (↥(box n) → A),
        f b * ∏ i : ↥(box n), (v.W.sensor.read (move u ω) i).mass (b i) := rfl
    rw [he]
    let _ : MeasurableSpace (Field 2) := info (D n) ⊔ info (R n)
    exact Finset.measurable_sum _ fun b _ => measurable_const.mul
      (Finset.measurable_prod _ fun i _ => hcell i (b i))
  have hshift := move_preserving v.system.normalized (embed (site j 0))
  have hpin := move_preserving v.system.normalized midshift
  have hs : ⇑(lift v (atSite v (piece F n) j 0).val) =ᵐ[μ]
      mean v.W n f ∘ move (embed (site j 0)) := by
    refine (lift_shift v (site j 0) (piece F n)).trans (hshift.quasiMeasurePreserving.ae_eq_comp ?_)
    rw [hf]
    exact lift_expand v n f
  refine hmean.aestronglyMeasurable.congr
    (((Lp.coeFn_compMeasurePreserving _ hpin).trans (hpin.quasiMeasurePreserving.ae_eq_comp hs)).trans ?_).symm
  exact .of_forall fun ω => by simp only [Function.comp_apply,move_add,u]

theorem centeredLayer_readable (F : regular v.fixed) (L n : ℕ) :
    AEStronglyMeasurable[info (D n) ⊔ info (R n)] (centeredLayer v F L n) μ := by
  let s := (positive L).filter fun j : ℤ => j ≤ (n:ℤ)
  let B (j : ℤ) := weight L j • shift v.system midshift (lift v (atSite v (piece F n) j 0).val)
  let C (j : ℤ) := weight L j • shift v.system midshift (lift v (atSite v (piece F n) (1-j) 0).val)
  have he : centeredLayer v F L n = ∑ j ∈ s, B j + ∑ j ∈ s, C j := by
    simp only [centeredLayer,layer,reflectedLayer,Submodule.coe_add,Submodule.coe_sum,
      Submodule.coe_smul_of_tower,map_add,map_sum,map_smul,B,C,s]
  have hsum {H : ℤ → Radial.Ambient Q}
      (h : ∀ j ∈ s, AEStronglyMeasurable[info (D n) ⊔ info (R n)] (H j) μ) :
      AEStronglyMeasurable[info (D n) ⊔ info (R n)] (∑ j ∈ s, H j : Radial.Ambient Q) μ := by
    have ht (S : Finset ℤ) (hS : ∀ j ∈ S, AEStronglyMeasurable[info (D n) ⊔ info (R n)] (H j) μ) :
        AEStronglyMeasurable[info (D n) ⊔ info (R n)] (fun ω => ∑ j ∈ S, H j ω) μ := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (aestronglyMeasurable_const (b := (0:ℝ)))
      | insert j S hj ih =>
        simp only [Finset.sum_insert hj]
        exact (hS j (Finset.mem_insert_self _ _)).add
          (ih fun i hi => hS i (Finset.mem_insert_of_mem hi))
    have he : ⇑(∑ j ∈ s, H j) =ᵐ[μ] fun ω => ∑ j ∈ s, H j ω :=
      (Lp.coeFn_finsetSum s H).trans (.of_forall fun _ => Finset.sum_apply _ _ _)
    exact (ht s h).congr he.symm
  have hw {j : ℤ} (hj : j ∈ s) : 1 ≤ j ∧ j ≤ (n:ℤ) :=
    ⟨(positive_mem.mp (Finset.mem_filter.mp hj).1).2,(Finset.mem_filter.mp hj).2⟩
  have hb := hsum (H := B) fun j hj => by
    have h := hw hj
    exact ((centered_piece_read v F n j (abs_le.mpr ⟨by omega,h.2⟩)).const_smul
      (weight L j)).congr (Lp.coeFn_smul _ _).symm
  have hc := hsum (H := C) fun j hj => by
    have h := hw hj
    have hd : |1-j| ≤ (n:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    exact ((centered_piece_read v F n _ hd).const_smul (weight L j)).congr (Lp.coeFn_smul _ _).symm
  rw [he]
  exact (hb.add hc).congr (Lp.coeFn_add _ _).symm

open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

theorem centered_error_pair (h : Joint Q) (z : space Q Δ)
    (F : regular v.fixed) (L t : ℕ) (y : Tangent) :
    ⟪forecast Q (lift v (error v F L y).val),face v.system h z t 0⟫ =
      ⟪zeroForecast Q (shift v.system midshift (lift v (error v F L 0).val)),
        insertion v.system h z (spot t 0 y+midshift) unit⟫ := by
  let E := lift v (error v F L 0).val
  let u := embed (site 0 y)
  have he : spot t 0 y + u = peak t + embed (site 0 0) := by
    change peak t-u+u = peak t+embed (site 0 0)
    rw [sub_add_cancel,site_zero,map_zero,add_zero]
  have hm (X : Radial.Ambient Q) :
      zeroForecast Q (shift v.system midshift X) = shift v.system midshift (forecast Q X) :=
    move_forecast v.system midshift_axis X
  calc
    _ = ⟪shift v.system u (forecast Q E),face v.system h z t 0⟫ := by
      rw [lateral_error v F L y,lift_site,forecast_shift]
    _ = ⟪forecast Q E,insertion v.system h z (spot t 0 y) unit⟫ := by
      conv_rhs => rw [← (shift v.system u).inner_map_map]
      rw [shift_insertion,he,face]
    _ = _ := by
      rw [hm,← shift_insertion v.system h z midshift (spot t 0 y),
        (shift v.system midshift).inner_map_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
