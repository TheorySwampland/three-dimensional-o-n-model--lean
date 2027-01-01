module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use a fixed fraction of each physical radius for the spin replacement. The normalization cancels the radius dependence of the one-arm estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

variable {T W : Table} {U V : Set (Point 2)} {M N : ℝ}

open Critical.Interaction (UnitTwoPoint)
open Zoom (lens lens_limit lens_grows point_bound)
open Mobius.Table (zoom unit word clean_induction)
open Stress.Geometry (radius_smul)
open MvPolynomial (X smul_eq_C_mul)
variable {v c : Point 2} {R r : ℝ}

private theorem inside (m : Mesh ν S p Q 1) (v : Point 2) (t : Spacing) :
    ∀ᶠ i in atTop, (StatisticalMechanics.move (m.site i v)
        (box (meshRadius (lens t (m.spacing i)))) : Set Site) ⊆
      position (m.spacing i) ⁻¹' Ball v (4*t.val) := by
  have ht := ((m.tracks v (Set.mem_univ _)).dist (tendsto_const_nhds (x := v))).add
    (lens_limit m.vanishing t)
  rw [dist_self,zero_add] at ht
  have hp : 0 < t.val := t.property
  filter_upwards [ht.eventually_lt_const (show t.val < 2*t.val by linarith only [hp])]
    with i hi z hz
  have hb : dist (position (m.spacing i) z) (position (m.spacing i) (m.site i v)) ≤
      (m.spacing i).val * (meshRadius (lens t (m.spacing i)):ℝ) := by
    rw [dist_eq_norm,← Table.position_sub,show ∀ y, ‖position (m.spacing i) y‖ =
      (m.spacing i).val * ‖y‖ from norm_sample_site _]
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
    change (m.spacing i).val * ‖m.site i v + u - m.site i v‖ ≤ _
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (mem_box_norm.mp hu) (m.spacing i).property.le
  have hd := (dist_triangle _ _ v).trans_lt
    ((add_le_add hb le_rfl).trans_lt ((add_comm _ _).trans_lt hi))
  change QFTInfra.Foundation.radius (position (m.spacing i) z - v) < _
  refine (Collision.Ring.radius_le_two_norm _).trans_lt ?_
  rw [dist_eq_norm] at hd
  linarith only [hd]

theorem atom (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hU : UnitTwoPoint (normalizedKernel Q) Δ) :
    ∃ K ≥ (1:ℝ), ∀ (d : Fin 2) (v : Point 2) (r : ℝ), 0 < r →
      Replaced hν S p Q (r^Δ • X (d,v)) (Ball v r) K := by
  obtain ⟨L,hL,h⟩ := point_bound hν
  refine ⟨max 1 ((4:ℝ)^Δ * L),le_max_left _ _,fun d v r hr m => ?_⟩
  let t : Spacing := ⟨r/4,div_pos hr (by norm_num)⟩
  have he : r = 4*t.val := (mul_div_cancel₀ r (by norm_num : (4:ℝ) ≠ 0)).symm
  rw [he]
  filter_upwards [inside m v t,(lens_grows m.vanishing t).eventually_gt_atTop 0,
    h hS hp hw hQ hU m.vanishing m.law t] with i hi hq hh
  let b := m.spacing i
  let z := (axialUnit hν b).val
  let y := m.site i v
  have ha : m.read hν ((4*t.val)^Δ • (X (d,v) : Table)) i =
      ((4:ℝ)^Δ * (t.val^Δ*z)) • (fun σ : SpinConfiguration 2 => (σ y).val d) := by
    funext σ
    rw [Mesh.read,Table.sample_smul,Pi.smul_apply,Table.sample,MvPolynomial.eval_X,
      Pi.smul_apply,smul_eq_mul,smul_eq_mul,Real.mul_rpow (by norm_num) t.property.le]
    exact (mul_assoc _ _ _).trans (by simp only [mul_assoc]; rfl)
  rw [ha]
  refine ⟨_,((replace_one hν y d hq).smul _).mono hi,fun σ => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,mul_assoc,abs_mul,abs_of_nonneg (Real.rpow_nonneg
    (by norm_num : (0:ℝ) ≤ 4) _)]
  exact (mul_le_mul_of_nonneg_left (hh y d σ) (by positivity)).trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
