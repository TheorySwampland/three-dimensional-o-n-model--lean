module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Countable
public import UniqueCFT.Entropy.Pulse.Cap
import UniqueCFT.Entropy.Isolated.Open
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Annular duality almost everywhere along every vertical slice.
The commutant of the two exterior components recovers exactly the
algebra between the nested disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table

open Filter MeasureTheory Real Set
open Loop (patch latitude Weight)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open scoped Topology

variable {a b c h θ r κ : ℝ} {n k l : ℕ}

open Metric
open Corner.Shape (radius radius_pos radius_strict)
open Latitude (widths belt)
open Physical (core hull thickness)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T : ℝ} {z : ℝ × ℝ}

def innerRadius (z : ℝ × ℝ) := radius (z.1-z.2)
def outerRadius (z : ℝ × ℝ) := radius (z.1+z.2)
def annulus (z : ℝ × ℝ) : Set ℂ :=
  ball 0 (outerRadius z) \ closedBall 0 (innerRadius z)

theorem angles (hz : z ∈ patch) :
    z.1-z.2 ∈ Ioo 0 π ∧ z.1+z.2 ∈ Ioo 0 π := by
  have hh : Icc (2/5) (11/5) ⊆ Ioo (0:ℝ) π :=
    fun _ ht => ⟨by linarith only [ht.1],by linarith only [ht.2,pi_gt_three]⟩
  exact ⟨hh (Loop.cap_mem hz (by simp)),hh (Loop.cap_mem hz (by simp))⟩

theorem radii (hz : z ∈ patch) : 0 < innerRadius z ∧ innerRadius z < outerRadius z :=
  ⟨radius_pos (angles hz).1,radius_strict (angles hz).1 (angles hz).2
    (by linarith only [Latitude.widths_pos hz.2])⟩

private theorem half (hr : r ∈ Ioo 0 π) : 0 < cos (r/2) :=
  cos_pos_of_mem_Ioo ⟨by linarith only [hr.1,pi_pos],by linarith only [hr.2]⟩

theorem scales (hz : z ∈ patch) :
    orbit z*(1-thickness (Loop.Ratio.radius z)) = innerRadius z ∧
    orbit z*(1+thickness (Loop.Ratio.radius z)) = outerRadius z := by
  obtain ⟨θ,r⟩ := z
  have h := Latitude.width_scale hz.1 hz.2
  have hm := (half (angles hz).1).ne'
  have hp := (half (angles hz).2).ne'
  have he : orbit (θ,r) = 2*sin θ / (cos θ + cos r) := by rw [orbit,add_comm (cos θ)]
  rw [mul_sub,mul_add,mul_one,h,he,add_comm (cos r)]
  dsimp only [innerRadius,outerRadius,radius] at *
  rw [← sub_div,← add_div,← mul_sub,← mul_add,sin_add_sin,sin_sub_sin,cos_add_cos,
    tan_eq_sin_div_cos,tan_eq_sin_div_cos]
  constructor <;> field_simp

theorem core_eq (hz : z ∈ patch) :
    magnify (orbit z) (core (Loop.Ratio.radius z)) = ball (0:ℂ) (innerRadius z) := by
  change orbit z • (ball (0:ℂ) (1-thickness (Loop.Ratio.radius z))) = _
  rw [smul_ball (orbit_pos hz).ne',smul_zero,Real.norm_of_nonneg (orbit_pos hz).le,(scales hz).1]

theorem hull_eq (hz : z ∈ patch) :
    magnify (orbit z) (hull (Loop.Ratio.radius z)) = ball (0:ℂ) (outerRadius z) := by
  change orbit z • (ball (0:ℂ) (1+thickness (Loop.Ratio.radius z))) = _
  rw [smul_ball (orbit_pos hz).ne',smul_zero,Real.norm_of_nonneg (orbit_pos hz).le,(scales hz).2]

theorem placed_annulus (hz : z ∈ patch) :
    magnify (orbit z) (ball 0 (1+thickness (Loop.Ratio.radius z)) \
      closedBall (0:ℂ) (1-thickness (Loop.Ratio.radius z))) = annulus z := by
  change orbit z • (ball (0:ℂ) _ \ closedBall 0 _) = _
  rw [smul_set_sdiff₀ (orbit_pos hz).ne',smul_closedBall' (orbit_pos hz).ne',
    smul_ball (orbit_pos hz).ne',smul_zero,Real.norm_of_nonneg (orbit_pos hz).le,(scales hz).1,
    (scales hz).2,annulus]

open Loop.Time

variable {τ : ℕ → ℝ} {V : Filter Light.Index}

/-- Additivity for open sets even when one component is unbounded. -/
theorem two_open (w : Seamless (planeNet G.net)) {U W : Set ℂ} (hu : IsOpen U) (hw : IsOpen W) :
    planeNet G.net (U ∪ W) ≤ join (planeNet G.net U) (planeNet G.net W) := by
  let A (n : ℕ) := (U ∪ W) ∩ ball (0:ℂ) n
  have hm : Monotone A := fun _ _ hl =>
    inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr hl))
  have he : U ∪ W = ⋃ n, A n := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.mpr ⟨n,hz,mem_ball_zero_iff.mpr hn⟩
  rw [he]
  refine UniqueCFT.Entropy.Isolated.planeNet_openLimit G.net A hm
    (fun _ => (hu.union hw).inter isOpen_ball) _ fun n => ?_
  rw [show A n = U ∩ ball (0:ℂ) n ∪ W ∩ ball (0:ℂ) n from union_inter_distrib_right ..]
  exact (w.union_le (hu.inter isOpen_ball) (hw.inter isOpen_ball)
    (isBounded_ball.subset inter_subset_right) (isBounded_ball.subset inter_subset_right)).trans
    (join_mono (w.planar.isotone inter_subset_left) (w.planar.isotone inter_subset_left))

theorem closure_annulus (hz : z ∈ patch) :
    closure (annulus z) =
      closedBall (0:ℂ) (outerRadius z) ∩ (ball (0:ℂ) (innerRadius z))ᶜ := by
  have hh : Codisjoint (interior (ball (0:ℂ) (outerRadius z)))
      (interior (closedBall (0:ℂ) (innerRadius z))ᶜ) := by
    rw [isOpen_ball.interior_eq,isClosed_closedBall.isOpen_compl.interior_eq,
      codisjoint_iff_compl_le_left,compl_compl]
    exact closedBall_subset_ball (radii hz).2
  rw [annulus,Set.sdiff_eq,closure_inter_of_codisjoint_interior hh,
    closure_ball _ ((radii hz).1.trans (radii hz).2).ne',closure_compl,
    interior_closedBall _ (radii hz).1.ne']

theorem strict_annulus (ht : θ ∈ belt) (hr : r ∈ widths) {s : ℝ} (hs : s ∈ widths) (hl : r < s) :
    closure (annulus (θ,r)) ⊆ annulus (θ,s) := by
  rw [closure_annulus (z := (θ,r)) ⟨ht,hr⟩]
  have h₁ : innerRadius (θ,s) < innerRadius (θ,r) :=
    radius_strict (angles (z := (θ,s)) ⟨ht,hs⟩).1 (angles (z := (θ,r)) ⟨ht,hr⟩).1
      (sub_lt_sub_left hl _)
  have h₂ : outerRadius (θ,r) < outerRadius (θ,s) :=
    radius_strict (angles (z := (θ,r)) ⟨ht,hr⟩).2 (angles (z := (θ,s)) ⟨ht,hs⟩).2
      (add_lt_add_right hl _)
  exact fun _ hz => ⟨closedBall_subset_ball h₂ hz.1,fun hi => hz.2 (closedBall_subset_ball h₁ hi)⟩

theorem annulus_nonempty (hz : z ∈ patch) : (annulus z).Nonempty := by
  obtain ⟨s,hs,hs'⟩ := exists_between (radii hz).2
  have hp := (radii hz).1.trans hs
  refine ⟨s,?_⟩
  simp only [annulus,Set.mem_sdiff,mem_ball_zero_iff,mem_closedBall_zero_iff,
    Complex.norm_real,Real.norm_of_nonneg hp.le,not_le]
  exact ⟨hs',hs⟩

def lower (G : Ground H) (z : ℝ × ℝ) := planeNet G.net (ball 0 (innerRadius z))
def upper (G : Ground H) (z : ℝ × ℝ) := planeNet G.net (ball 0 (outerRadius z))

theorem annulus_exact (w : Seamless (planeNet G.net)) (hz : z ∈ patch)
    (he : (planeNet G.net (closure (annulus z))ᶜ).commutant = planeNet G.net (annulus z)) :
    truncateRail (upper G z) (lower G z) = planeNet G.net (annulus z) := by
  refine le_antisymm ?_ (le_meet.mpr ⟨w.planar.isotone sdiff_subset,
    w.planar.locality (disjoint_left.mpr fun _ h h' => h.2 (ball_subset_closedBall h'))⟩)
  rw [← he,truncateRail_eq,closure_annulus hz,compl_inter,compl_compl]
  apply anti
  refine (two_open w isClosed_closedBall.isOpen_compl isOpen_ball).trans (join_mono ?_ le_rfl)
  exact w.planar.locality (disjoint_left.mpr fun _ h h' => h (ball_subset_closedBall h'))

theorem countable_annulus [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (ht : θ ∈ belt) :
    {r ∈ widths | truncateRail (upper G (θ,r)) (lower G (θ,r)) ≠
      planeNet G.net (annulus (θ,r))}.Countable := by
  have hc := Dual.countable_exception (D := fun r => annulus (θ,r)) (I := widths) q
    (fun _ _ => isBounded_ball.subset sdiff_subset)
    (fun _ _ => isOpen_ball.sdiff isClosed_closedBall)
    (fun r hr => annulus_nonempty (z := (θ,r)) ⟨ht,hr⟩)
    (fun _ hr _ hs => strict_annulus ht hr hs)
  refine hc.mono ?_
  intro r hr
  exact ⟨hr.1,fun he =>
    hr.2 (annulus_exact (z := (θ,r)) ⟨q.planar,q.circles⟩ ⟨ht,hr.1⟩ he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table
