module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Geometry.Relay

/-! Compress the relay to a finite stochastic report of a pair
of magnetic records. Its accuracy applies to any finite reading
of the chosen remote region. -/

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

open Forward.Region (inner zone inner_compact zone_open inner_zone zones_apart record localSet outside)
open Forward.Magnetic (Letters letters)

structure Record (h : Realizes ν S p u Q) (U : Ultrafilter ℕ) (t w s : ℝ)
    (R : ℕ → Set Site) (d : ℝ) where
  gap : ℝ
  pos : 0 < gap
  labels : Letters h U (inner t w gap true) (inner t w gap false)
    (zone t w gap true) (zone t w gap false) d
  count : ℕ
  p : ℕ → Row labels.m × Row labels.k → Fin count → ℝ
  bound : ∀ n z i, p n z i ∈ Set.Icc (0:ℝ) 1
  sum : ∀ n z, ∑ i, p n z i = 1
  forecast : ∀ᶠ n in (U : Filter ℕ),
    Forecast (localSet h t w s n) (bandAt h t w s n) (R n)
      (fun i σ => p n (key h labels.b labels.c labels.m labels.k n σ) i) (8*d)

private theorem collect {I J : Type} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {x : ℕ → Patch.Spin → I} {y : ℕ → Patch.Spin → J}
    (f : Aperture h t w s R) (hu : (U : Filter ℕ) ≤ atTop)
    (hν : IsFreeBoundaryState betaChi ν)
    (hd : 0 < d) (hd' : d ≤ 1) (ha : 0 < a)
    (hi : Forward.Region.inner t w a true ⊆ D) (hj : Forward.Region.inner t w a false ⊆ E)
    (hX : ∀ᶠ n in (U : Filter ℕ), Forward.Screen.Accurate (Collar.table h D n)
      (Collar.table h E n ∪ Collar.table h (Forward.Region.zone t w a true ∪ Forward.Region.zone t w a false)ᶜ n)
      (x n) d)
    (hZ : ∀ᶠ n in (U : Filter ℕ), Forward.Screen.Accurate (Collar.table h E n)
      (Collar.table h D n ∪ Collar.table h (Forward.Region.zone t w a true ∪ Forward.Region.zone t w a false)ᶜ n)
      (y n) d)
    (hY : ∀ᶠ n in atTop, ∃ (W : Finset Site) (V : Equator.Window.Ramp.Panel) (X : ℝ),
      (W : Set Site) = Turn.bandAt h t w s n ∧
      let e := turn (level t u n)
      (V.support : Set Site) ⊆ e '' Collar.table h (Forward.Region.inner t w a true) n ∪
        e '' Collar.table h (Forward.Region.inner t w a false) n ∧
      Forward.Screen.Screens ν ((Forward.Region.record t u w n).image e) (W.image e)
        (e '' R n) V X d) :
    ∃ (m : ℕ) (r : ℕ → I × J → Fin m → ℝ),
      (∀ n k s, r n k s ∈ Set.Icc (0:ℝ) 1) ∧ (∀ n k, ∑ s, r n k s = 1) ∧
      ∀ᶠ n in (U : Filter ℕ),
        Forecast (Forward.Region.localSet h t w s n) (Turn.bandAt h t w s n) (R n)
          (fun s σ => r n (x n σ,y n σ) s) (8*d) := by
  have hw := f.width
  obtain ⟨N,hN,hcost⟩ := Forward.Compress.precision (I × J) hd
  let T := Forward.Screen.Code I J N
  let z := fun n σ => (x n σ,y n σ)
  have h₀ : ∀ᶠ n in (U : Filter ℕ),
      ∃ y : I × J → T → ℝ, (∀ k s, y k s ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ k, ∑ s, y k s = 1) ∧
      Forecast (Forward.Region.localSet h t w s n) (Turn.bandAt h t w s n) (R n)
        (fun s σ => y (z n σ) s) (8*d) := by
    have ht' := f.pos
    have ho'' := Forward.Region.outside h ht' (by positivity : 0 < 21*w/20) (by linarith : 21*w/20 < 5*w/2)
    filter_upwards [hY.filter_mono hu,(f.outside_panels ha).filter_mono hu,
      ho''.filter_mono hu,f.far.filter_mono hu,f.off.filter_mono hu,hX,hZ]
      with n hn hout hbox hfar hoff h₁ h₂
    obtain ⟨W,V,X,hW,hV,hc⟩ := hn
    let e := turn (level t u n)
    let P := Forward.Region.record t u w n
    let Y := R n
    have hP : Disjoint Y (P : Set Site) :=
      Set.disjoint_left.mpr fun x hx hy => (hfar x hx).not_gt (Metric.mem_ball.mp (hbox hy))
    have hK : Disjoint Y (W : Set Site) := by
      rw [hW]
      exact hoff.mono_right Set.sdiff_subset
    have hD : (↑(P ∪ W) : Set Site) ∪ Y ⊆
        Collar.table h (Forward.Region.zone t w a true ∪ Forward.Region.zone t w a false)ᶜ n := by
      rw [Finset.coe_union,hW]
      exact hout
    have hv : (V.support : Set Site) ⊆
        e '' Collar.table h D n ∪ e '' Collar.table h E n :=
      hV.trans (Set.union_subset_union (Set.image_mono (Set.preimage_mono hi))
        (Set.image_mono (Set.preimage_mono hj)))
    have hp := turn_preserving NonGaussian.Threshold.free_at_chi (level t u n)
    have hz := Forward.Screen.physical hp (turn_embedding _) hν hd hd' hP hK hv hc hD h₁ h₂ hN hcost
    rw [Finset.coe_union,hW] at hz
    exact hz
  obtain ⟨r,hy,htot,hf⟩ := indexed_forecast (Forward.Region.localSet h t w s)
    (Turn.bandAt h t w s) R z h₀
  exact ⟨_,r,hy,htot,hf⟩

theorem Aperture.report (f : Aperture h t w s R)
    (hu : (U : Filter ℕ) ≤ atTop) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hd : 0 < d) (hd' : d ≤ 1) :
    Nonempty (Record h U t w s R d) := by
  have hw := f.width
  obtain ⟨a,ha,hY⟩ := f.relay hν hd
  obtain ⟨z⟩ := letters h hu hν hS hQ
    (inner_compact t w a true) (inner_compact t w a false)
    (zone_open t w a true) (zone_open t w a false)
    (inner_zone t hw ha true) (inner_zone t hw ha false) (zones_apart t w ha) hd
  obtain ⟨m,y,hy,htot,hf⟩ := collect (x := letter h z.b z.m) (y := letter h z.c z.k)
    f hu hν hd hd' ha z.left_inner z.right_inner z.first z.second hY
  exact ⟨⟨a,ha,z,m,y,hy,htot,hf⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass
end
