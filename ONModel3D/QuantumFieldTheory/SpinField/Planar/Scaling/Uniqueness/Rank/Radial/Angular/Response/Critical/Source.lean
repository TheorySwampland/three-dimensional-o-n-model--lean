module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Arbitrary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Curry

/-! A reached critical wall supplies the two-copy source with the
original lattice normalization and the original centered heat bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Interaction hiding radius
open Stress.Geometry
open Thermal.Infrared.Correlation (tick tick_unit)
open Thermal.Infrared.Moving.Kelvin
open Thermal.Dose.Leg (Geometry)
open Wall.Read (clock gain innerWall)
open Wall.Read.Word (ladder Reached)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Thermal.Bond (D D_pos width)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Planar.Recovery.Layer.Match.Sphere (unit)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {d : ℝ} {p : Ultrafilter ℕ}

def rowData (ν : Thermal.Bond.State) (S : LatticeFamily) (f : RealTest)
    (Q : FieldLaw 2) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i) (d : ℝ) : Data (ℕ × ℕ) :=
  measuredData ν
    (fun r => probe (dimension f Q) Planar.Recovery.Layer.Match.Sphere.unit
      (spacing hu r) (amplitude ν S f Q hh hu r)) (price ν u d)

theorem source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hh : 0 < gain Q)
    (g : Geometry (normalizedKernel Q) (dimension f Q))
    {x : Wall.Read.space Q (dimension f Q)}
    (hR : Reached ν hS f Q h.pos p d x)
    (hL : ∃ L > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in p,
      (tick j)^d * ‖innerWall ν (clock j) (u i)‖ ≤ L) :
    Source (ladder p) (rowData ν S f Q hh h.pos d) x := by
  obtain ⟨α,C,hα,hα',hC,hs⟩ := scale_bound hν hS hf hw h hh
  obtain ⟨L,_,hWall⟩ := hL
  let a := spacing h.pos
  let b := amplitude ν S f Q hh h.pos
  let ξ := fun r => probe (dimension f Q) Planar.Recovery.Layer.Match.Sphere.unit (a r) (b r)
  have hA : Thermal.Length.Return.Active ν :=
    (Wall.Read.Word.experiment hν u).active.exists.choose_spec
  have hScale : ∀ᶠ r in ladder p, Mean.Scaled ν α C (a r) (b r) :=
    eventually_curry_iff.mpr (.of_forall fun j => (hs j).filter_mono hk)
  have ha : Tendsto (fun r => (a r).val) (ladder p) (𝓝 0) :=
    Tendsto.curry (.of_forall fun j =>
      (show Tendsto (fun i => (a (j,i)).val) atTop (𝓝 0) from spacing_zero h j).mono_left hk)
  have hW : ∀ᶠ r in ladder p, (tick r.1)^d * ‖innerWall ν (clock r.1) (u r.2)‖ ≤ L :=
    eventually_curry_iff.mpr hWall
  refine ⟨measured_split ν ξ (price ν u d),?_,?_,?_⟩
  · exact .of_forall fun r _ hB => readPair_nonpos hν
      (mul_nonneg (Real.rpow_nonneg (tick_unit _).1.le _) (inv_nonneg.mpr (D_pos hν _).le)) hB
  · intro U hU hd n q
    exact Mean.strong_curry (v := fun _ => ν) (r := a) (c := b) hk g hα hα' hC.le
      (.of_forall fun j => (hs j).mono fun _ hi => ⟨hA,hi⟩) hU hd q
      (.of_forall fun j => mean_reads hν hS hf h hh g j q)
  · intro U hU hd n q
    refine probed_any g ha (evaluate ν u d) q hU hd ?_ ?_
      (fun _ hg => trial_limit hS hh h.pos hR g q hg)
    · obtain ⟨B,hB,hb⟩ := Mean.mass_bound hU hd (dimension f Q)
      exact cost_bound hν hA hU hα hα' (hScale.mono fun _ hi => hi.probe_bound hd hα hC.le hB hb)
        (eventually_curry_iff.mpr (.of_forall fun j => (excluded_probe h hh j hd).filter_mono hk)) hW q
    · intro R hR hfar
      have hf : ∀ᶠ r in ladder p, ∀ z ∈ R,
          (Mean.bare (a r) (b r)).site z ∈
            (Thermal.Bond.ball (width ((clock r.1).val/8) (u r.2)) : Set Site)ᶜ :=
        eventually_curry_iff.mpr (.of_forall fun j =>
          ((excluded_tile h j).filter_mono hk).mono fun i hi z hz => hi z (hfar z hz))
      simpa only [Mean.bare_eq] using cost_bound hν hA hR hα hα'
        (hScale.mono fun _ hi => hi.bare_bound R) hf hW q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical
end
