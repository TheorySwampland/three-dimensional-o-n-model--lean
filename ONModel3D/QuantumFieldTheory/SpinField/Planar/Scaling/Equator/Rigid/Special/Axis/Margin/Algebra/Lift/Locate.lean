module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Develop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Coordinates
import Mathlib.Topology.MetricSpace.Thickening

/-! Small product letters have a spatial disk whose time translates stay in the prescribed open set. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Letter

open Critical (RealTest)
open Filter Metric QFTInfra.Foundation Set
open Margin (location wedgeCoordinates slabTime slabTime_shrinks)
open Equator.Loop.Time.Light.Plane (rectangle)
open UniqueCFT.Geometry.Wedge (ofSpaceTime shifted)
open UniqueCFT.Geometry.Pulse (develop)
open Turn (Event)

def LocalIn (b : Letter) (O : Set UniqueCFT.Geometry.Wedge.Point) : Prop :=
  ∃ (d e y : ℂ) (r : ℝ), 0 < r ∧
    (∀ x ∈ tsupport b.spatial, (⟨x 1,x 0⟩ : ℂ) ∈ rectangle d e) ∧
    rectangle d e ⊆ ball y r ∧
    ∀ s ∈ tsupport b.temporal,
      develop (ball y r) ⊆ shifted (ofSpaceTime s 0 0) O

private theorem time_shift_dist (w : UniqueCFT.Geometry.Wedge.Point) (s t : ℝ) :
    dist (w + ofSpaceTime s 0 0) (w + ofSpaceTime t 0 0) = |s-t| := by
  rw [dist_add_left]
  simp only [ofSpaceTime,zero_sub,zero_add,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,
    neg_sub_neg]
  rw [abs_sub_comm t s]
  simp only [max_eq_right (show (0:ℝ) ≤ |s-t| from abs_nonneg _),max_self]

theorem localIn_of_compact {O : Set UniqueCFT.Geometry.Wedge.Point} (ho : IsOpen O)
    {K : Set Event} (hK : IsCompact K) (hsub : K ⊆ location 0 ⁻¹' O) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, ∀ i : Fin 2, (⟨i,n,p⟩ : Letter).LocalIn O := by
  classical
  have hc : Continuous (location 0) := by unfold location ofSpaceTime; fun_prop
  let P := location 0 '' K
  obtain ⟨δ,hδ,hmargin⟩ := (hK.image hc).exists_thickening_subset_open ho (image_subset_iff.mpr hsub)
  let f : Event → ℝ := K.indicator (fun _ => 1)
  have hs : Function.support f = K := by
    ext p
    by_cases hp : p ∈ K <;> simp [f,Function.mem_support,hp]
  have hs' : tsupport f = K := by
    rw [tsupport,hs,hK.isClosed.closure_eq]
  have hf : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hK hs.subset
  have hP : tsupport f ⊆ location 0 ⁻¹' thickening (δ/2) P := by
    rw [hs']
    exact fun p hp => self_subset_thickening (half_pos hδ) P (mem_image_of_mem _ hp)
  filter_upwards [Trace.developed isOpen_thickening hf hP,slabTime_shrinks (δ/2) (half_pos hδ)]
    with n hn ht p hp i
  obtain ⟨d,e,y,r,hr,hi,hbe,hd⟩ := hn p (hs'.symm ▸ hp)
  refine ⟨d,e,y,r,hr,hi,hbe,?_⟩
  intro s hs w hw
  change s ∈ tsupport (slabTime n ∘ Homeomorph.subRight p.1) at hs
  rw [tsupport_comp_eq_preimage] at hs
  change s-p.1 ∈ tsupport (slabTime n) at hs
  have htime : |s-p.1| < δ/2 := by
    simpa only [mem_ball,Real.dist_eq,sub_zero] using ht hs
  obtain ⟨q,hq,hclose⟩ := mem_thickening_iff.mp (hd hw)
  apply hmargin
  refine mem_thickening_iff.mpr ⟨q,hq,?_⟩
  rw [← add_halves δ]
  exact (dist_triangle _ (w + ofSpaceTime p.1 0 0) _).trans_lt
    (add_lt_add ((time_shift_dist _ _ _).trans_lt htime) hclose)

theorem localIn_eventually {O : Set UniqueCFT.Geometry.Wedge.Point} (ho : IsOpen O)
    (i : Fin 2) (f : RealTest) (hf : Projection.Inside (wedgeCoordinates ⁻¹' O) f) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ tsupport ⇑f,
      (⟨i,n,Reading.event x⟩ : Letter).LocalIn O := by
  have hsub : Reading.event '' tsupport ⇑f ⊆ location 0 ⁻¹' O := by
    rintro _ ⟨x,hx,rfl⟩
    change location 0 (Reading.event x) ∈ O
    rw [Margin.location_event,← Margin.wedgeCoordinates_apply]
    exact hf.2 hx
  filter_upwards [localIn_of_compact ho (hf.1.isCompact.image Reading.event.continuous) hsub] with n hn x hx
  exact hn _ (mem_image_of_mem _ hx) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Letter
end
