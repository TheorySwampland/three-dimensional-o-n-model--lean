module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Joint.Limit

/-! Combine the exact-site limit, the one-site calibration and simultaneous
subproduct estimates on the same survey list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain.Joining
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype κ] [DecidableEq κ]
    {F : Frame κ} {b : Book κ}
    {m g : ℕ} {ψ : RealTest} {p σ L lo hi ε : ℝ}

open Product (Markov physical)
open Critical.Interaction (Kernel UnitTwoPoint)
open Meet.Calibration (Ratio)
open QFTInfra.Foundation (Point)
variable {μ Q : FieldLaw 2} {W : Reader (A × Tag.Bits)} {k : Kernel 2}
    {G : Reference.Source} {δ ℓ c ρ C B : ℝ} {j : ℕ} {z : List Signal.Mark}
    {x : Index z → Point 2} {d : Index z → ℝ}
    (s : Spherical.Data μ k δ) (hg : Reference.Generates G μ)
    (K : Channel (width m) (A × Tag.Bits))

include s hg in
theorem field_word {Y E : ℝ} (hu : UnitTwoPoint k δ) (hs : Spherical.Smooth k)
    (hψ : Pack.Probe Q ψ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hℓ : 0 < ℓ) (he : 2/ℓ ≤ C)
    (h : Close μ W δ ψ ℓ σ L) (ht : Meet.Restart.Tight W) (hm : Markov μ)
    (hv : LayoutAt m g j σ L C c ρ k δ z Y)
    (hb : Product.Priced μ W δ ℓ m g C B) (hB : Real.exp (B * Product.cost m g z.get) ≤ E) :
    let u := referenceMass (K := K) (g := g) (H := thickness 4 j) Tag.mark z (W.sensor.draw μ)
    let v := normalized u (surface μ W m g ∘ z.get)
    ∃ q : ℕ → Index z → Field 2 → ℝ,
      Tendsto (fun n => ∫ ω, word univ (q n) ω ∂μ.toMeasure) atTop (𝓝 Y) ∧
      (∀ i, 0 < u i) ∧
      (∀ i, (Real.sqrt (u i))⁻¹ ≤ Real.exp (ρ*j)) ∧
      (∀ S, Second μ.toMeasure (word S v) E) ∧
      ∀ᶠ n in atTop,
        (∀ i, Second μ.toMeasure (v i - q n i) (loss C L * Real.exp (-c*j))) ∧
        ∀ T, ∀ i ∉ T, Second μ.toMeasure (rest univ T i v (q n))
          E := by
  intro u v
  obtain ⟨x,d,hx,rfl⟩ := hv
  have hv := field_record s hg K hu hψ hd hd' hC hL hσ hσ' hℓ he h ht hm hx
  have hD (i) := And.intro (hx.range i).positive (hx.range i).high
  have hh (i) : (Real.sqrt (u i))⁻¹ ≤ C * (d i)^δ := (hv i).2.1
  let q := fun n => physical μ W δ ℓ m g z.get x d (zoom n)
  have hq := joint_limit s hg hu hd hd' hψ hx.placed hD hh hC h hL hσ hσ' hm hb hs hx.distinct
  refine ⟨q,hq,fun i => (hv i).1,fun i => (hv i).2.2.1,?_,?_⟩
  · intro S
    have he' := hb _ _ d u unit (hx.placed unit le_rfl) hD hh S S
    rw [show word S (Meet.Marker.mix S v (physical μ W δ ℓ m g z.get x d unit)) = word S v from
      funext (Meet.Marker.mixed_full _ _ _)] at he'
    exact Meet.Calibration.enlarge he' (Real.exp_pos _).le hB
  refine .of_forall fun n => ⟨fun i => (hv i).2.2.2 n,fun T i _ => ?_⟩
  exact Meet.Calibration.enlarge (hb _ _ d u (zoom n) (hx.placed _ (zoom_small _)) hD hh T
    (univ.erase i)) (Real.exp_pos _).le hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
