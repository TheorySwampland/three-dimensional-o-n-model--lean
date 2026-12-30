module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Geometry.Foot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner

/-! A single sheet relay, in coordinates centered on the plane,
works after the full exact ring has been read. Its panel fits
inside the two off-plane compact sets. -/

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
open NonGaussian (betaChi boxSum)
open Equator.Window
open Equator.Arm.Opening.Guard (Flat)
open scoped Classical Topology

namespace Region

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s r v d : ℝ}
    {h : Realizes ν S p u Q} {n : ℕ} {x : Site}

theorem band_flat {W : Finset Site} (hW : (W : Set Site) = Turn.bandAt h t w s n) :
    Flat (W.image (turn (level t u n))) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  have he := (Turn.mem_face.mp (show y ∈ Turn.bandAt h t w s n by rwa [← hW]).1).1
  change (level t u n : ℤ) - y 2 = 0
  rw [he,sub_self]

theorem screen (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hw : 0 < w) (ht : 16*w < t) (ho : 5*w/2 < Turn.outsideRadius w s)
    (ho' : Turn.outsideRadius w s < 3*w) (hd : 0 < d) :
    ∃ a > (0:ℝ), ∀ᶠ n in atTop, ∃ (W : Finset Site) (U : Ramp.Panel) (X : ℝ),
      (W : Set Site) = Turn.bandAt h t w s n ∧
      let e := turn (level t u n)
      (U.support : Set Site) ⊆ e '' Collar.table h (inner t w a true) n ∪
        e '' Collar.table h (inner t w a false) n ∧
      Screen.Screens ν ((record t u w n).image e) (W.image e) (e '' distant h t w s n) U X d := by
  have ht' : 0 < t := by linarith
  obtain ⟨L,c,_,hc,he⟩ := Equator.Prior.Sheet.relay hν 1 1 (d^2/8) (by positivity)
  let a := min (w/2) (c*w/3)
  have ha : 0 < a := by unfold a; positivity
  have ha₂ : 2*a ≤ w := by linarith only [show a ≤ w/2 from min_le_left ..]
  have ha₃ : 3*a ≤ c*w := by linarith only [show a ≤ c*w/3 from min_le_right ..]
  have hr : 0 < 6*w/5 := by positivity
  have hh := (size_limit h hr.le).eventually_const_lt (show w < 6*w/5 by linarith)
  refine ⟨a,ha,?_⟩
  filter_upwards [ring_finite h hw ht' ho',far h hw ht ho,double_box h hw ht',
    inside h ht' hr (by linarith : 9*w/8 < 6*w/5),hh,
    Metric.tendsto_nhds.mp (level_limit h ht') a ha,(span_limit h hr).eventually he]
    with n hn hf hhi hlo hw' ht₀ hY
  obtain ⟨W,hW⟩ := hn
  let e := turn (level t u n)
  obtain ⟨U,hu,hsep,hcmi⟩ := hY 0 (W.image e) (band_flat hW).covered
  refine ⟨W,U,boxSum ν (relay u w n),hW,?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp (hu.1 hx)
    have h₃ : 9*w/8 < dist (location (Window.mesh h n) y) (center t) :=
      lt_of_not_ge fun h' => h₂ (turned.mpr (hlo (Metric.mem_closedBall.mpr h')))
    have h₄ := Metric.mem_ball.mp (hhi (turned.mp h₁))
    rw [Real.dist_eq] at ht₀
    have h₅ := away hc hw ho ha₂ ha₃ hw' ht₀ h₃ h₄ fun z hz =>
      hsep _ hx _ (Finset.mem_image_of_mem _ (show z ∈ W from by
        change z ∈ (W : Set Site)
        rwa [hW]))
    rcases inner_sides h₃.le h₄.le h₅ with hp | hp
    · exact .inl ⟨y,hp,rfl⟩
    exact .inr ⟨y,hp,rfl⟩
  intro C hC
  rw [UniqueCFT.Entropy.cmi_symm]
  refine hcmi _ _ (Finset.image_subset_iff.mpr fun x hx =>
    turned.mpr (record_relay hw t u n hx)) (Finset.disjoint_left.mpr ?_)
  intro x hx hx'
  obtain ⟨y,hy,rfl⟩ := hC hx
  have h₁ := Metric.mem_ball.mp (hhi (turned.mp hx'))
  exact h₁.not_ge ((by linarith : 49*w/20 ≤ 5*w/2).trans (hf y hy))

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
