module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Volume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read a translated table against one state on a large sphere. If
its ball is inside, only the primary coefficient enters up to one
product of norms. If it is outside, the original word pairing returns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (lift lift_expand lift_shift word offset chamber remote chamber_mem remote_mem)
open Stress.Insertion.Radial (Eigen Lowest)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Annulus.Symmetry.Physical.Translation (shift)
open Stress.Fixed.Construction.Mesh.Root (embed)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap translate)
open Recovery.Strong.Magnetic (info info_mono)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ} (hj : Joint Q)
local notation "G" => magneticExtension (normalizedKernel Q)

include hj in
theorem inner_move {x : Point 2} {r R : Spacing} (hr : r.val + radius x ≤ R.val)
    (F : Radial.interior Q x r) :
    ∃ hF : F.val ∈ Radial.interior Q 0 R,
      ‖Radial.inward s 0 R ⟨F.val,hF⟩‖ ≤ ‖Radial.inward s x r F‖ := by
  have ht (y : Point 2) : radius y ≤ radius (y-x) + radius x := by
    have h := Current.Lattice.Unique.radius_triangle y 0 x
    rw [sub_zero,sub_zero,← Geometry.radius_neg (x-y),neg_sub] at h
    exact h
  have h₁ : chamber x r ⊆ chamber 0 R := by
    intro y hy
    change radius (y-x) < r.val at hy
    change radius (y-0) < R.val
    rw [sub_zero]
    linarith only [ht y,hy,hr]
  have h₂ : remote 0 R ⊆ remote x r := by
    intro y hy
    change R.val < radius (y-0) at hy
    rw [sub_zero] at hy
    change r.val < radius (y-x)
    linarith only [ht y,hy,hr]
  have hF : F.val ∈ Radial.interior Q 0 R :=
    (chamber_mem s 0 R _).mpr (((chamber_mem s x r _).mp F.property).mono (info_mono h₁))
  refine ⟨hF,?_⟩
  let w := Radial.inward s 0 R ⟨F.val,hF⟩
  have hw : chart s hj 0 R w ∈ Radial.exterior s x r :=
    (remote_mem s x r _).mpr
      (((remote_mem s 0 R _).mp (chart_outside s 0 R hj w)).mono (info_mono h₂))
  have h₃ : ‖w‖*‖w‖ ≤ ‖Radial.inward s x r F‖ * ‖w‖ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    refine (chart_inner s 0 R hj w ⟨F.val,hF⟩).symm.trans_le ?_
    rw [show ⟪F.val,chart s hj 0 R w⟫ = _ from Radial.pairing s x r F ⟨_,hw⟩]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (Radial.outward_norm s x r ⟨_,hw⟩).trans_eq ((chart s hj 0 R).norm_map w)
  rcases (norm_nonneg w).eq_or_lt with h | h
  · exact h.symm.le.trans (norm_nonneg _)
  exact le_of_mul_le_mul_right h₃ h

theorem lift_move (v : Model Q Δ m A) (y : regular v.fixed) (i : Site) :
    lift v (shiftMap v.fixed v.homogeneous i y).val = shift v.system (embed i) (lift v y.val) :=
  Lp.ext ((lift_shift v i y).trans
    (Lp.coeFn_compMeasurePreserving _
      (Annulus.move_preserving v.system.normalized _)).symm)

theorem inside_pair (a : Observation v d z) (hz : Eigen G Δ d z) (hl : Lowest z)
    {M n : ℕ} {i : Site} (hi : (Model.ball n).val + radius (embed i) ≤ (Model.ball M).val)
    (X : space Q Δ) {g : (↥(box n) → A) → ℝ} {y : regular v.fixed}
    (hloc : Localized n y) (hy : y.val = (Hilbert.tests v.q).expand (box n) g) :
    |⟪chart v.system hj 0 (Model.ball M) X,lift v (shiftMap v.fixed v.homogeneous i y).val⟫ -
      ((Model.ball M).val^d)⁻¹ * (((Model.ball M).val^d)⁻¹ * a.read y)| ≤
      ‖X - ((Model.ball M).val^d)⁻¹ • z‖ * ‖(v.cylinder g).read v.system‖ := by
  let R := Model.ball M
  have hR : 0 < R.val^d := Real.rpow_pos_of_pos R.property d
  obtain ⟨F,hF,hr⟩ := offset v.system (v.cylinder g) (embed i)
  have hp := Annulus.move_preserving v.system.normalized (embed i)
  have he : lift v (shiftMap v.fixed v.homogeneous i y).val = F.val := by
    rw [lift_move,hy]
    exact Lp.ext (((Lp.coeFn_compMeasurePreserving _ hp).trans
      (hp.quasiMeasurePreserving.ae_eq_comp (lift_expand v n g))).trans hF.symm)
  obtain ⟨hF',hn⟩ := inner_move v.system hj hi F
  rw [hr] at hn
  let Y := Radial.inward v.system 0 R ⟨F.val,hF'⟩
  have h₁ (w : space Q Δ) : ⟪chart v.system hj 0 R w,F.val⟫ = ⟪w,Y⟫ := by
    rw [real_inner_comm,real_inner_comm Y w]
    exact chart_inner v.system 0 R hj w ⟨F.val,hF'⟩
  have h₂ : R.val^d * ⟪z,Y⟫ = a.read y := by
    have hs : shift v.system (embed i) (lift v y.val) ∈ Radial.interior Q 0 R := by
      rw [← lift_move,he]
      exact hF'
    have ha := answer_move v.system hj hz hl (embed i) (supported v hloc) hs
    rw [← lift_move,he] at ha
    have hb : answer v.system hj d z (Model.ball n) (lift v y.val) = a.read y := by
      rw [exact_lift v hy,answer_local,a.local_read hy,real_inner_comm]
      rfl
    rw [← h₁]
    exact ha.trans hb
  have h₃ : ⟪z,Y⟫ = (R.val^d)⁻¹ * a.read y := by
    rw [← h₂,inv_mul_cancel_left₀ hR.ne']
  rw [he]
  change |⟪chart v.system hj 0 R X,F.val⟫ - (R.val^d)⁻¹ * ((R.val^d)⁻¹ * a.read y)| ≤ _
  rw [h₁,← h₃,← real_inner_smul_left,← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

theorem outside_pair (v : Model Q Δ m A) {M n : ℕ} {i : Site}
    (hi : (Model.ball M).val + (Model.ball n).val < radius (embed i))
    (f : (↥(box M) → A) → ℝ) {y : regular v.fixed} {g : (↥(box n) → A) → ℝ}
    (hy : y.val = (Hilbert.tests v.q).expand (box n) g) :
    ⟪(Hilbert.tests v.q).expand (box M) f,(shiftMap v.fixed v.homogeneous i y).val⟫ =
      ⟪chart v.system hj 0 (Model.ball M) ((v.cylinder f).read v.system),
        lift v (shiftMap v.fixed v.homogeneous i y).val⟫ := by
  have hg : (M:ℝ)+n < ‖i‖ := by
    have h := hi.trans_le (Collision.Ring.radius_le_two_norm (embed i))
    rw [Stress.Fixed.Construction.Mesh.Height.embed_norm] at h
    change 2*((M:ℝ)+1)+2*((n:ℝ)+1) < 2*‖i‖ at h
    linarith only [h]
  obtain ⟨F,hF,hr⟩ := offset v.system (v.cylinder g) (embed i)
  have hp := Annulus.move_preserving v.system.normalized (embed i)
  have he : lift v (shiftMap v.fixed v.homogeneous i y).val = F.val := by
    rw [lift_move,hy]
    exact Lp.ext (((Lp.coeFn_compMeasurePreserving _ hp).trans
      (hp.quasiMeasurePreserving.ae_eq_comp (lift_expand v n g))).trans hF.symm)
  have ho : F.val ∈ Radial.exterior v.system 0 (Model.ball M) :=
    apart_exterior v.system (by rw [sub_zero,add_comm]; exact hi) F.property
  have hq := Radial.pairing v.system 0 (Model.ball M) ((v.cylinder f).vector v.system) ⟨_,ho⟩
  rw [he,chart_outer v.system 0 (Model.ball M) hj _ ⟨_,ho⟩]
  refine Eq.trans ?_ hq
  rw [Meet.Restart.Layer.shiftMap_apply,hy,word v f g i hg,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(v.cylinder f).represents v.system,hF] with ω h₁ h₂
  simp only [Real.inner_apply,h₁,h₂,Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
