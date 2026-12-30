module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Geometry.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Outer.Offsets
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Local.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Clear

/-! The only transport needed for the annular discriminator is
one-way absolute continuity from a neighborhood of asymmetric
insertions to the original axial pair. -/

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

def moved (Y : H.Family (Ratio.frame A G) D) (k : Label Γ) (m : ℕ) (t x y : ℝ) :=
  transported Y k m (t+(x-y)/2) ((x+y)/2)

def law (Y : H.Family (Ratio.frame A G) D) (k : Label Γ) (m : ℕ) (t x y : ℝ)
    (a : Γ) (z : Idx) :=
  (inserted (moved Y k m t x y) z a).toMeasure

theorem zero_law (Y : H.Family (Ratio.frame A G) D) (k : Label Γ) (m : ℕ) (t x y : ℝ) :
    law Y k m t x y 0 = fun _ => vacuum := by
  let : Nonempty Spin := nonempty_of_isProbabilityMeasure vacuum
  funext z
  have ho := Turn.transported_zero Y k m (t+(x-y)/2) ((x+y)/2) z
  have he : fieldMeasure (moved Y k m t x y z 0) =
      (PhaseDiagram.XY.freeState betaChi).toFiniteMeasure :=
    Subtype.ext (Wall.Separation.Patch.Chamber.origin ho.1 ho.2)
  rw [law,inserted,he,Wall.Separation.Patch.normalizedLaw]
  simp only [ProbabilityMeasure.toFiniteMeasure_normalize_eq_self]

def Lift (h : Realizes ν S p u Q) (Y : H.Family (Ratio.frame A G) D) (k : Label Γ)
    (L : Ultrafilter Idx) : Prop :=
  ∀ t w s, Design Q t w s → ∀ m, Ready Y k m → 4*t < Axial.far m →
    ∀ O : ℕ → Set Site, (∀ᶠ n in atTop, O n ⊆ wall h t w s n ∪ Collar.table h (openWall t w) n) →
    ∀ μ : Idx → Measure Spin, ∀ e > (0:ℝ),
      (∀ x ∈ Set.Ioo (0:ℝ) e, ∀ y ∈ Set.Ioo (0:ℝ) e,
        Dominates L (O ∘ Prod.snd) μ (law Y k m t x y k.val)) →
      Dominates L (O ∘ Prod.snd) μ
        (fun z => (fieldMeasure (H.experiments Y k m z k.val)).toMeasure)

theorem Aperture.moved_laws (f : Aperture h t w s R) (c : Ring h t w s d J)
    (hr : Heat.Regular A u) (ha : Boundary.Access A u) (hb : Boundary.Magnetic r hν id A)
    (hg : Detection.Mixing.RegularHeat P) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hl : (L : Filter Idx) ≤ atTop.curry (U : Filter ℕ)) (hu : (U : Filter ℕ) ≤ atTop)
    (hf : Collar.Forecast h L Prod.snd t (face h t w s ∘ Prod.snd) B)
    (hd : 0 < d) (hR : Ready Y k m) (hY : Fields Y) (hm : 4*t < Axial.far m) :
    ∃ e > (0:ℝ), ∀ x ∈ Set.Ioo (0:ℝ) e, ∀ y ∈ Set.Ioo (0:ℝ) e, ∀ a : Γ,
      Dominates L (whole h t w s R ∘ Prod.snd) (reference J R ∘ Prod.snd) (law Y k m t x y a) ∧
      StepDensity h L Prod.snd (complete h (L : Filter Idx) Prod.snd t hS (face h t w s ∘ Prod.snd))
        (remote h t w s R ∘ Prod.snd) (whole h t w s R ∘ Prod.snd)
        (reference (bandAt h t w s) R ∘ Prod.snd) (law Y k m t x y a) := by
  have hj : Tendsto Prod.snd (L : Filter Idx) atTop :=
    (tendsto_snd.mono_left (hl.trans curry_le_prod)).mono_right hu
  obtain ⟨e,he,hc⟩ := Turn.transported_box (Y := Y) (k := k) (L := (L : Filter Idx))
    h hν hS hp hw f.pos hd
  refine ⟨min e t,lt_min he f.pos,?_⟩
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hy'
  have ht : 2*((x+y)/2) < Axial.far m := by linarith
  obtain ⟨hz,hq⟩ := hc ⟨hx,h₁⟩ ⟨hy,h₃⟩ hR ht hu hl hY a
  obtain ⟨q,hq',hj'⟩ := Turn.transported_mass hR hr.grows (by positivity : 0 < (x+y)/2)
    ht hl hY (t+(x-y)/2) a
  have ho : 0 < outsideRadius w s := by linarith only [f.width,f.outer]
  exact f.compare c r hν hS hQ hj hf (hj'.eventually_const_lt hq')
    (Turn.transported_tests hr ha hb hg hS f.pos f.width ho hl hu hR hY hx hy h₄ ht a) hz hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass
end
