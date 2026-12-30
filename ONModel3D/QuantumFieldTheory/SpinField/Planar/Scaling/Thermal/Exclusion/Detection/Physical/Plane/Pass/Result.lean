module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Lift

/-! Annular magnetic separation for the actual signed experiment,
reduced to one-sided transport from an open range of placements.
The two relay radii share the face and its vacuum projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass

open Filter MeasureTheory Critical Uniqueness StatisticalMechanics
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure)
open Wall.Separation.Patch (inserted Dominates StepDensity complete)
open NonGaussian (betaChi)
open Equator.Rigid (Measured)
open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Delete.Exterior (Motion)
open Turn (transported Fields face wing ring bandAt wall openWall closedWall insideRadius outsideRadius)
open QFTInfra.Foundation
open scoped Topology

local notation "Spin" => SpinConfiguration 2
local notation "Idx" => ℕ × ℕ

variable {ν : ProbabilityMeasure Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d : ℝ} {Γ : Type*} [AddCommGroup Γ] {U : Ultrafilter ℕ} {L : Ultrafilter Idx}
    {P : Fiber} [CompleteSpace P.E] {A : Frame P (U : Filter ℕ)} {H : Sector P Γ}
    {k : Label Γ} {m : ℕ} {D : Label Γ → Requirement P (U : Filter ℕ) u}
    {G : Motion P} {Y : H.Family (Ratio.frame A G) D}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Spin} {X : Ξ → Field 2} {r : Collar.Sample h ρ π X}
    {hν : IsFreeBoundaryState betaChi ν} {J R : ℕ → Set Site} {B : Idx → Set Site}

open Wall.Separation (Clear)
open Wall.Separation.Patch (Contest)
open Design (extra)
open Turn (boxAt zone)

theorem Lift.clear (hL : Lift h Y k L) (hr : Heat.Regular A u)
    (ha : Boundary.Access A u) (hb : Boundary.Magnetic r hν id A)
    (hg : Detection.Mixing.RegularHeat P) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hl : (L : Filter Idx) ≤ atTop.curry (U : Filter ℕ)) (hu : (U : Filter ℕ) ≤ atTop)
    (hY : Fields Y) (f : Design Q t w s)
    (hR : Ready Y k m) (hm : 4*t < Axial.far m)
    (hc : Contest L (H.experiments Y k m) k.val (boxAt t u ∘ Prod.snd)) :
    Clear h L Prod.snd (fun z => H.experiments Y k m z k.val) t := by
  have hj : Tendsto Prod.snd (L : Filter Idx) atTop :=
    (tendsto_snd.mono_left (hl.trans curry_le_prod)).mono_right hu
  obtain ⟨V,hV,hv,hT⟩ := Turn.thick_table h hν hS hQ hj f.pos f.width
  obtain ⟨hF,hJ⟩ := f.regular.predict f.width f.room f.upper r hν hS hQ hj
  have hD := Turn.local_dominates h f.width f.room f.upper hm hR hl hu k
  simp only [pairs,exchange_measure] at hD
  have hd := half_pos f.inner
  obtain ⟨e,he,h₁⟩ := (f.broad h).moved_laws (f.first_ring h) hr ha hb hg hS
    hp hw hQ hl hu hF hd hR hY hm
  have hF' : Collar.Forecast h (L : Filter Idx) Prod.snd t (face h t (fine w) (scale w s) ∘ Prod.snd)
      (zone h t w ∘ Prod.snd) := by rw [f.face_eq h]; exact hF
  obtain ⟨b,hb',h₂⟩ := (f.narrow h hv).moved_laws (f.second_ring h) hr ha hb hg hS
    hp hw hQ hl hu hF' hd hR hY hm
  have hh : e/2 ∈ Set.Ioo (0:ℝ) e := ⟨half_pos he,half_lt_self he⟩
  have hvac := (h₁ _ hh _ hh 0).2
  rw [zero_law] at hvac
  refine f.detect h hS hj hV hv k.property hc hF.recovers hJ hT hD hvac ?_ ?_
  · refine hL t w s f m hR hm _ (.of_forall fun n => ?_) _ e he
      (fun x hx y hy => (h₁ x hx y hy k.val).1)
    rintro x (hx|hx)
    · exact .inl (.inr hx)
    exact .inl (.inl hx.1)
  refine hL t w s f m hR hm _ (.of_forall fun n => ?_) _ b hb' ?_
  · rintro x (hx|hx)
    · exact .inl (.inr hx)
    exact .inr (hv hx.1)
  intro x hx y hy
  have hh₂ := (h₂ x hx y hy k.val).1
  unfold whole at hh₂ ⊢
  rw [f.face_eq h] at hh₂
  exact hh₂

theorem Lift.cleared (hL : Lift h Y k L) (hr : Heat.Regular A u)
    (ha : Boundary.Access A u) (hb : Boundary.Magnetic r hν id A)
    (hg : Detection.Mixing.RegularHeat P) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hl : (L : Filter Idx) ≤ atTop.curry (U : Filter ℕ)) (hu : (U : Filter ℕ) ≤ atTop)
    (hY : Fields Y) : H.Cleared (j := id) Y k h L := by
  rw [Sector.cleared_iff]
  intro t ht
  obtain ⟨w,s,f⟩ := design Q ht
  refine Eventually.frequently ?_
  filter_upwards [ready hr.grows Y k,Axial.far_limit.eventually_gt_atTop (4*t),
    H.contest Y k hr.grows ht] with m hR hm hc
  exact hL.clear hr ha hb hg hS hp hw hQ hl hu hY f hR hm (hc L hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass
end
