module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Develop
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sufficiently small letters centered on a compact test support stay local throughout their time average. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Letter

open Critical (RealTest)
open Critical.Rotation (Plane)
open Filter Metric QFTInfra.Foundation Set
open Margin (location wedgeCoordinates slabTime slabTime_shrinks spatialWindow spatialWindow_shrinks windowOf)
open Projection.Inversion (region)
open Equator.Loop.Time.Light.Plane (rectangle mem_rectangle)
open UniqueCFT.Geometry.Wedge (ofSpaceTime shifted)
open UniqueCFT.Geometry.Pulse (develop)
open Turn (Event)

def Local (b : Letter) : Prop :=
  ∃ (d e y : ℂ) (r : ℝ), 0 < r ∧
    (∀ x ∈ tsupport b.spatial, (⟨x 1,x 0⟩ : ℂ) ∈ rectangle d e) ∧
    rectangle d e ⊆ ball y r ∧
    ∀ s ∈ tsupport b.temporal,
      develop (ball y r) ⊆ shifted (ofSpaceTime s 0 0) (wedgeCoordinates '' Transfer.past 1)

private theorem location_time_dist (p : Event) (s : ℝ) :
    dist (location 0 (s,p.2)) (location 0 p) = |s-p.1| := by
  simp only [location,zero_add,ofSpaceTime,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero]
  rw [show p.2 0-s-(p.2 0-p.1) = -(s-p.1) by ring,
    show p.2 0+s-(p.2 0+p.1) = s-p.1 by ring,abs_neg]
  simp only [max_eq_right (show 0 ≤ |s-p.1| from abs_nonneg _),max_self]

theorem local_of_compact {K : Set Event} (hK : IsCompact K) (hsub : K ⊆ Reading.event '' region) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, ∀ i : Fin 2, (⟨i,n,p⟩ : Letter).Local := by
  let O := wedgeCoordinates '' Transfer.past 1
  have ho : IsOpen O := wedgeCoordinates.toHomeomorph.isOpenMap _ (Transfer.past_open 1)
  have hloc : Continuous (location 0) := by unfold location ofSpaceTime; fun_prop
  have hKO : location 0 '' K ⊆ O := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨X,hX,rfl⟩ := hsub hp
    refine ⟨X,?_,(Margin.wedgeCoordinates_apply X).trans (Margin.location_event X).symm⟩
    change |X 0| + ‖Projection.Inversion.plane X‖ < 1 at hX
    change ‖Projection.Inversion.plane X‖ < 1-X 0
    linarith only [hX,le_abs_self (X 0)]
  obtain ⟨δ,hδ,hmargin⟩ := (hK.image hloc).exists_thickening_subset_open ho hKO
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  filter_upwards [spatialWindow_shrinks (r/3) (by positivity),slabTime_shrinks r hr] with n hn ht p hp i
  let y : ℂ := ⟨p.2 1,p.2 0⟩
  refine ⟨⟨p.2 1-r/3,p.2 0-r/3⟩,⟨p.2 1+r/3,p.2 0+r/3⟩,y,r,hr,?_,?_,?_⟩
  · intro x hx
    change x ∈ tsupport (spatialWindow n ∘ Homeomorph.subRight p.2) at hx
    rw [tsupport_comp_eq_preimage] at hx
    change x-p.2 ∈ tsupport (spatialWindow n) at hx
    have hx' : ‖x-p.2‖ < r/3 := by
      simpa only [mem_ball,dist_zero_right] using hn hx
    have h (j : Fin 2) : p.2 j-r/3 ≤ x j ∧ x j ≤ p.2 j+r/3 := by
      have hj : ‖x j-p.2 j‖ ≤ r/3 := (PiLp.norm_apply_le (x-p.2) j).trans hx'.le
      rw [Real.norm_eq_abs,abs_le] at hj
      constructor <;> linarith only [hj.1,hj.2]
    exact ⟨⟨(h 1).1,(h 0).1⟩,(h 1).2,(h 0).2⟩
  · intro z hz
    rw [mem_rectangle] at hz
    dsimp only at hz
    rw [mem_ball,dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    have h₁ : |(z-y).re| ≤ r/3 := by
      change |z.re-p.2 1| ≤ r/3
      exact abs_le.mpr ⟨by linarith only [hz.1.1],by linarith only [hz.2.1]⟩
    have h₂ : |(z-y).im| ≤ r/3 := by
      change |z.im-p.2 0| ≤ r/3
      exact abs_le.mpr ⟨by linarith only [hz.1.2],by linarith only [hz.2.2]⟩
    linarith only [hr,h₁,h₂]
  · intro s hs w hw
    change s ∈ tsupport (slabTime n ∘ Homeomorph.subRight p.1) at hs
    rw [tsupport_comp_eq_preimage] at hs
    change s-p.1 ∈ tsupport (slabTime n) at hs
    have hs' : |s-p.1| < r := by
      simpa only [mem_ball,Real.dist_eq,sub_zero] using ht hs
    have hw' := Trace.causal_ball (s,p.2) hw
    change dist (w+ofSpaceTime s 0 0) (location 0 (s,p.2)) < r at hw'
    change w+ofSpaceTime s 0 0 ∈ O
    apply hmargin
    refine mem_thickening_iff.mpr ⟨location 0 p,mem_image_of_mem _ hp,?_⟩
    rw [← show r+r = δ by exact add_halves δ]
    exact (dist_triangle _ (location 0 (s,p.2)) _).trans_lt
      (add_lt_add hw' ((location_time_dist p s).trans_lt hs'))

theorem local_eventually {f : RealTest} (hf : Projection.Inside region f) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ tsupport (windowOf f), ∀ i : Fin 2, (⟨i,n,p⟩ : Letter).Local :=
  local_of_compact (Margin.windowOf_compact hf.1).isCompact
    ((Margin.windowOf_inside hf.1).mp hf)

theorem local_eventually_complex {f : SchwartzMap (Point 2) ℂ}
    (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ region) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ tsupport (⇑f ∘ Reading.event.symm),
      ∀ i : Fin 2, (⟨i,n,p⟩ : Letter).Local := by
  change ∀ᶠ n : ℕ in atTop, ∀ p ∈ tsupport (⇑f ∘ Reading.event.toHomeomorph.symm),
    ∀ i : Fin 2, (⟨i,n,p⟩ : Letter).Local
  refine local_of_compact (hf.comp_homeomorph Reading.event.toHomeomorph.symm).isCompact ?_
  rw [tsupport_comp_eq_preimage,Reading.event.toHomeomorph.preimage_symm]
  exact image_mono hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Letter
end
