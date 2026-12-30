module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Geometry.Layout

/-! The two halves of the screening annulus occupy disjoint open
sets. Their closed interiors stay a fixed distance from the
actual plane even when its lattice height varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Critical Uniqueness StatisticalMechanics PhaseDiagram
open Recovery (location)
open QFTInfra.Foundation
open Metric (ball closedBall)
open Turn (center level localBoxAt local_iff center_distance box_small size_limit level_limit)
open Selection.Network.Eliminate.Origin.Outside (turn turn_apply)
open scoped Classical Topology

namespace Region

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s r v d : ℝ}
    {h : Realizes ν S p u Q} {n : ℕ} {x : Site}

def normal (t : ℝ) (upper : Bool) (z : Point 2) := if upper then z 2 - t else t - z 2

def zone (t w d : ℝ) (upper : Bool) :=
  {z : Point 2 | 11*w/10 < dist z (center t) ∧ dist z (center t) < 5*w/2 ∧
    d < normal t upper z}

def inner (t w d : ℝ) (upper : Bool) :=
  {z : Point 2 | 9*w/8 ≤ dist z (center t) ∧ dist z (center t) ≤ 49*w/20 ∧
    2*d ≤ normal t upper z}

theorem normal_continuous (t : ℝ) (b : Bool) : Continuous (normal t b) := by
  cases b
  · exact continuous_const.sub (continuous_apply _)
  exact (continuous_apply _).sub continuous_const

theorem zone_open (t w d : ℝ) (b : Bool) : IsOpen (zone t w d b) := by
  simp only [zone,Set.ofPred_and]
  exact (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    ((isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_const (normal_continuous _ _)))

theorem inner_compact (t w d : ℝ) (b : Bool) : IsCompact (inner t w d b) := by
  refine (isCompact_closedBall (center t) (49*w/20)).of_isClosed_subset ?_
    (fun _ hz => Metric.mem_closedBall.mpr hz.2.1)
  simp only [inner,Set.ofPred_and]
  exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    ((isClosed_le (continuous_id.dist continuous_const) continuous_const).inter
      (isClosed_le continuous_const (normal_continuous _ _)))

theorem inner_zone (t : ℝ) (hw : 0 < w) (hd : 0 < d) (b : Bool) :
    inner t w d b ⊆ zone t w d b := by
  rintro z ⟨h₁,h₂,h₃⟩
  exact ⟨by linarith,by linarith,by linarith⟩

theorem zones_apart (t w : ℝ) (hd : 0 < d) :
    Disjoint (zone t w d true) (zone t w d false) := by
  refine Set.disjoint_left.mpr fun z hu hv => ?_
  have h₁ : d < z 2 - t := hu.2.2
  have h₂ : d < t - z 2 := hv.2.2
  linarith

theorem local_out (h : Realizes ν S p u Q) (hw : 0 < w) (ht : 16*w < t)
    (ho : 5*w/2 < Turn.outsideRadius w s) (hd : 0 < d) :
    ∀ᶠ n in atTop, localSet h t w s n ∪ distant h t w s n ⊆
      Collar.table h (zone t w d true ∪ zone t w d false)ᶜ n := by
  have ht' : 0 < t := by linarith
  filter_upwards [outside h ht' (by positivity : 0 < 21*w/20) (by linarith : 21*w/20 < 11*w/10),
    Metric.tendsto_nhds.mp (level_limit h ht') d hd,far h hw ht ho] with n hb hn hf x hx
  have he (b : Bool) : location (Window.mesh h n) x ∉ zone t w d b := by
    intro hm
    rcases hx with (hm' | hm') | hm'
    · exact (Metric.mem_ball.mp (hb hm')).not_ge hm.1.le
    · have hz : location (Window.mesh h n) x 2 =
          (Window.mesh h n).val * (level t u n : ℝ) := by
        simp [location,(Turn.mem_face.mp hm'.1).1]
      rw [Real.dist_eq] at hn
      have ha := hm.2.2
      unfold normal at ha
      rw [hz] at ha
      split at ha <;> linarith only [ha,(abs_lt.mp hn).1,(abs_lt.mp hn).2]
    exact hm.2.1.not_ge (hf x hm')
  exact fun h' => h'.elim (he true) (he false)

theorem inner_sides {z : Point 2} (hl : 9*w/8 ≤ dist z (center t))
    (hr : dist z (center t) ≤ 49*w/20) (hv : 2*d ≤ |z 2 - t|) :
    z ∈ inner t w d true ∪ inner t w d false := by
  rcases le_or_gt 0 (z 2 - t) with a | a
  · exact .inl ⟨hl,hr,by rwa [abs_of_nonneg a] at hv⟩
  rw [abs_of_neg a,neg_sub] at hv
  exact .inr ⟨hl,hr,hv⟩

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
