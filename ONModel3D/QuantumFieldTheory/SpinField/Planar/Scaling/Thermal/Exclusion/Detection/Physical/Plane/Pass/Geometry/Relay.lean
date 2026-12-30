module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Geometry.Aperture

/-! The same white relay works with an independent outer
radius and with all of the additional remote records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open Recovery (location)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open NonGaussian (betaChi)
open Turn (center level size_limit level_limit face bandAt)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open Forward (Forecast Layout Split letter key letter_on key_measurable indexed_forecast)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι} {R : ℕ → Set Site}

open Equator.Window
open NonGaussian (boxSum)
open Forward.Region (record inner record_relay inside turned double_box span_limit band_flat away inner_sides)

theorem Aperture.relay (f : Aperture h t w s R) (hν : IsFreeBoundaryState betaChi ν)
    (hd : 0 < d) :
    ∃ a > (0:ℝ), ∀ᶠ n in atTop, ∃ (K : Finset Site) (U : Ramp.Panel) (X : ℝ),
      (K : Set Site) = bandAt h t w s n ∧
      let e := turn (level t u n)
      (U.support : Set Site) ⊆ e '' Collar.table h (inner t w a true) n ∪
        e '' Collar.table h (inner t w a false) n ∧
      Forward.Screen.Screens ν ((record t u w n).image e) (K.image e) (e '' R n) U X d := by
  have hw := f.width
  have ht' := f.pos
  have ho := f.outer
  obtain ⟨L,c,_,hc,he⟩ := Equator.Prior.Sheet.relay hν 1 1 (d^2/8) (by positivity)
  let a := min (w/2) (c*w/3)
  have ha : 0 < a := by unfold a; positivity
  have ha₂ : 2*a ≤ w := by linarith only [show a ≤ w/2 from min_le_left ..]
  have ha₃ : 3*a ≤ c*w := by linarith only [show a ≤ c*w/3 from min_le_right ..]
  have hr : 0 < 6*w/5 := by positivity
  have hh := (size_limit h hr.le).eventually_const_lt (show w < 6*w/5 by linarith)
  refine ⟨a,ha,?_⟩
  filter_upwards [f.finite_band,f.far,double_box h hw ht',
    inside h ht' hr (by linarith : 9*w/8 < 6*w/5),hh,
    Metric.tendsto_nhds.mp (level_limit h ht') a ha,(span_limit h hr).eventually he]
    with n hn hf hhi hlo hw' ht₀ hY
  obtain ⟨W,hW⟩ := hn
  let e := turn (level t u n)
  obtain ⟨U,hu,hsep,hcmi⟩ := hY 0 (W.image e) (band_flat hW).covered
  refine ⟨W,U,boxSum ν (Forward.Region.relay u w n),hW,?_,?_⟩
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass
end
