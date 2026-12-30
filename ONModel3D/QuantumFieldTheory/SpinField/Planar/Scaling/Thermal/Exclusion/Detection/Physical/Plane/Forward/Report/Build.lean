module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Report.Properties
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Geometry.Relay

/-! Combine the sheet relay with the two regional letters.
The resulting forecast controls the complete distant table on
the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open Turn (center level)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι}

private theorem build {I J : Type} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {x : ℕ → Patch.Spin → I} {y : ℕ → Patch.Spin → J}
    (h : Realizes ν S p u Q) (hu : (U : Filter ℕ) ≤ atTop)
    (hν : IsFreeBoundaryState betaChi ν)
    (hw : 0 < w) (ht : 16*w < t) (ho : 5*w/2 < Turn.outsideRadius w s)
    (hd : 0 < d) (hd' : d ≤ 1) (ha : 0 < a)
    (hi : Region.inner t w a true ⊆ D) (hj : Region.inner t w a false ⊆ E)
    (hX : ∀ᶠ n in (U : Filter ℕ), Screen.Accurate (Collar.table h D n)
      (Collar.table h E n ∪ Collar.table h (Region.zone t w a true ∪ Region.zone t w a false)ᶜ n)
      (x n) d)
    (hZ : ∀ᶠ n in (U : Filter ℕ), Screen.Accurate (Collar.table h E n)
      (Collar.table h D n ∪ Collar.table h (Region.zone t w a true ∪ Region.zone t w a false)ᶜ n)
      (y n) d)
    (hY : ∀ᶠ n in atTop, ∃ (W : Finset Site) (V : Equator.Window.Ramp.Panel) (X : ℝ),
      (W : Set Site) = Turn.bandAt h t w s n ∧
      let e := turn (level t u n)
      (V.support : Set Site) ⊆ e '' Collar.table h (Region.inner t w a true) n ∪
        e '' Collar.table h (Region.inner t w a false) n ∧
      Screen.Screens ν ((Region.record t u w n).image e) (W.image e)
        (e '' Region.distant h t w s n) V X d) :
    ∃ (m : ℕ) (r : ℕ → I × J → Fin m → ℝ),
      (∀ n k s, r n k s ∈ Set.Icc (0:ℝ) 1) ∧ (∀ n k, ∑ s, r n k s = 1) ∧
      ∀ᶠ n in (U : Filter ℕ),
        Forecast (Region.localSet h t w s n) (Turn.bandAt h t w s n) (Region.distant h t w s n)
          (fun s σ => r n (x n σ,y n σ) s) (8*d) := by
  obtain ⟨N,hN,hcost⟩ := Compress.precision (I × J) hd
  let T := Screen.Code I J N
  let z := fun n σ => (x n σ,y n σ)
  have h₀ : ∀ᶠ n in (U : Filter ℕ),
      ∃ y : I × J → T → ℝ, (∀ k s, y k s ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ k, ∑ s, y k s = 1) ∧
      Forecast (Region.localSet h t w s n) (Turn.bandAt h t w s n) (Region.distant h t w s n)
        (fun s σ => y (z n σ) s) (8*d) := by
    have ht' : 0 < t := by linarith
    have ho'' := Region.outside h ht' (by positivity : 0 < 21*w/20) (by linarith : 21*w/20 < 5*w/2)
    filter_upwards [hY.filter_mono hu,(Region.local_out h hw ht ho ha).filter_mono hu,
      ho''.filter_mono hu,(Region.far h hw ht ho).filter_mono hu,hX,hZ]
      with n hn hout hbox hfar h₁ h₂
    obtain ⟨W,V,X,hW,hV,hc⟩ := hn
    let e := turn (level t u n)
    let P := Region.record t u w n
    let Y := Region.distant h t w s n
    have hP : Disjoint Y (P : Set Site) :=
      Set.disjoint_left.mpr fun x hx hy => (hfar x hx).not_gt (Metric.mem_ball.mp (hbox hy))
    have hK : Disjoint Y (W : Set Site) := by
      rw [hW]
      exact Set.disjoint_left.mpr fun _ hx => hx.2
    have hD : (↑(P ∪ W) : Set Site) ∪ Y ⊆
        Collar.table h (Region.zone t w a true ∪ Region.zone t w a false)ᶜ n := by
      rw [Finset.coe_union,hW]
      exact hout
    have hv : (V.support : Set Site) ⊆
        e '' Collar.table h D n ∪ e '' Collar.table h E n :=
      hV.trans (Set.union_subset_union (Set.image_mono (Set.preimage_mono hi))
        (Set.image_mono (Set.preimage_mono hj)))
    have hp := turn_preserving NonGaussian.Threshold.free_at_chi (level t u n)
    have hz := Screen.physical hp (turn_embedding _) hν hd hd' hP hK hv hc hD h₁ h₂ hN hcost
    rw [Finset.coe_union,hW] at hz
    exact hz
  obtain ⟨r,hy,htot,hf⟩ := indexed_forecast (Region.localSet h t w s)
    (Turn.bandAt h t w s) (Region.distant h t w s) z h₀
  exact ⟨_,r,hy,htot,hf⟩

theorem finite (h : Realizes ν S p u Q) (hu : (U : Filter ℕ) ≤ atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hw : 0 < w) (ht : 16*w < t) (ho : 5*w/2 < Turn.outsideRadius w s)
    (ho' : Turn.outsideRadius w s < 3*w) (hd : 0 < d) (hd' : d ≤ 1) :
    Nonempty (FiniteReport h U t w s d) := by
  obtain ⟨a,ha,hY⟩ := Region.screen h hν hw ht ho ho' hd
  obtain ⟨f⟩ := Magnetic.letters h hu hν hS hQ
    (Region.inner_compact t w a true) (Region.inner_compact t w a false)
    (Region.zone_open t w a true) (Region.zone_open t w a false)
    (Region.inner_zone t hw ha true) (Region.inner_zone t hw ha false) (Region.zones_apart t w ha) hd
  obtain ⟨m,y,hy,htot,hf⟩ := build (x := letter h f.b f.m) (y := letter h f.c f.k)
    h hu hν hw ht ho hd hd' ha f.left_inner f.right_inner f.first f.second hY
  exact ⟨⟨a,ha,f,m,y,hy,htot,hf⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
