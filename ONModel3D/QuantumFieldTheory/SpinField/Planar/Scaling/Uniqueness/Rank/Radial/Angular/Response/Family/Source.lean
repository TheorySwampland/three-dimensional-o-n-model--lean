module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Reached
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Arbitrary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Curry

/-! Moving inner magnetic windows produce the same source on the
original critical magnetic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Interaction hiding radius
open Stress.Geometry
open Stress (magneticExtension)
open Stress.Shear.Net.Window (radial radial_eq)
open Stress.Multiple.Expansion.Window (Block Valid kelvin window)
open Thermal.Dose.Leg (Geometry)
open Thermal.Infrared.Correlation (tick)
open Thermal.Infrared.Moving.Kelvin
open Wall.Read (clock gain sample_far vectorize)
open Wall.Read.Word (ladder item vectorize_item)
open Wall.Read.Word.Variable (Reached innerWall)
open Wall.Read.Word.Start (bounded)
open Response.Critical (spacing amplitude scale_bound mean_reads spacing_zero excluded_probe excluded_tile)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Thermal.Bond (ball width)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u t : ℕ → ℕ} {Q : FieldLaw 2} {d : ℝ} {p : Ultrafilter ℕ} {n : ℕ}

private theorem trial_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hh : 0 < gain Q) (hu : ∀ i, 0 < u i) (ht : ∀ i, 0 < t i)
    (hT : Tendsto t (p : Filter ℕ) atTop) (hroom : ∀ L : ℕ, ∀ᶠ i in p, L*t i ≤ u i)
    {x : Wall.Read.space Q (dimension f Q)}
    (hR : Reached ν hS f Q hu (fun i => bounded ν hS f (ht i)) p d x)
    (hK : Geometry (normalizedKernel Q) (dimension f Q)) (q : Fin n → Bool)
    {g : Fin n → RealTest} (hg : Valid g) :
    Tendsto (fun r => evaluation ν hS f u ht d r
      (smear (spacing hu r) (amplitude ν S f Q hh hu r) q (kelvin (dimension f Q/2) ∘ g)))
      (ladder p) (𝓝 (∫ z, moment x q z * tensor g z)) := by
  let A := item q (massWindow_valid (dimension f Q) hg)
  rw [Thermal.Infrared.Moving.Kelvin.moment hK.conformal x q hg]
  have hL := hR A
  rw [show A = item q (massWindow_valid (dimension f Q) hg) from rfl,
    vectorize_item hK.conformal,inner_sum] at hL
  simp only [real_inner_smul_right] at hL
  have he (l : Spin.Color n) :
      radial (normalizedKernel Q) (dimension f Q)
        ((⟨n,l,kelvin (dimension f Q/2) ∘ g⟩ : Block).invert (dimension f Q)) =
      window (magneticExtension (normalizedKernel Q)) (dimension f Q) l (massWindow (dimension f Q) ∘ g) :=
    radial_eq hK.conformal ((exterior _ l hg).valid _)
  simp only [he]
  refine hL.congr' ?_
  filter_upwards [comparisons (f := f) (d := d) hν hS ht hT hroom] with r hr
  rw [hr _ (by rw [sample_eq hS hh hu q hg]; exact sample_far ν hS f Q _ _ _ _),
    sample_eq hS hh hu q hg,Wall.Read.Word.Variable.sample_measure]
  rfl

def rowData (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i) (ht : ∀ i, 0 < t i) (d : ℝ) :
    Data (ℕ × ℕ) :=
  ⟨fun r => probe (dimension f Q) Planar.Recovery.Layer.Match.Sphere.unit
      (spacing hu r) (amplitude ν S f Q hh hu r),
    fun _ => Lattice.scalar ν,evaluation ν hS f u ht d,
    fun i => readPair ν (frame ν hS f u ht d i)⟩

theorem source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hh : 0 < gain Q)
    (ht : ∀ i, 0 < t i) (hT : Tendsto t (p : Filter ℕ) atTop)
    (hroom : ∀ L : ℕ, ∀ᶠ i in p, L*t i ≤ u i)
    (g : Geometry (normalizedKernel Q) (dimension f Q))
    {x : Wall.Read.space Q (dimension f Q)}
    (hR : Reached ν hS f Q h.pos (fun i => bounded ν hS f (ht i)) p d x)
    (hL : ∃ L > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in p,
      (tick j)^d * ‖innerWall ν (clock j) (u i) (bounded ν hS f (ht i))‖ ≤ L) :
    Source (ladder p) (rowData ν hS f Q hh h.pos ht d) x := by
  obtain ⟨α,C,hα,hα',hC,hs⟩ := scale_bound hν hS hf hw h hh
  obtain ⟨L,_,hWall⟩ := hL
  let a := spacing h.pos
  let b := amplitude ν S f Q hh h.pos
  have hA : Thermal.Length.Return.Active ν :=
    (Wall.Read.Word.experiment hν u).active.exists.choose_spec
  have hScale : ∀ᶠ r in ladder p, Mean.Scaled ν α C (a r) (b r) :=
    eventually_curry_iff.mpr (.of_forall fun j => (hs j).filter_mono hk)
  have ha : Tendsto (fun r => (a r).val) (ladder p) (𝓝 0) :=
    Tendsto.curry (.of_forall fun j =>
      (show Tendsto (fun i => (a (j,i)).val) atTop (𝓝 0) from spacing_zero h j).mono_left hk)
  have hW := square_price hν hS ht hT hroom (eventually_curry_iff.mpr hWall)
  refine ⟨fun i a b => readPair_split ν (frame ν hS f u ht d i) a b,?_,?_,?_⟩
  · exact .of_forall fun r _ hB => frame_nonpos hν hS ht r hB
  · intro U hU hd n q
    exact Mean.strong_curry (v := fun _ => ν) (r := a) (c := b) hk g hα hα' hC.le
      (.of_forall fun j => (hs j).mono fun _ hi => ⟨hA,hi⟩) hU hd q
      (.of_forall fun j => mean_reads hν hS hf h hh g j q)
  · intro U hU hd n q
    refine probed_any g ha (evaluation ν hS f u ht d) q hU hd ?_ ?_
      (fun _ hg => trial_limit hν hS hh h.pos ht hT hroom hR g q hg)
    · obtain ⟨B,hB,hb⟩ := Mean.mass_bound hU hd (dimension f Q)
      exact cost_bound hA hU hα hα' (hScale.mono fun _ hi => hi.probe_bound hd hα hC.le hB hb)
        (eventually_curry_iff.mpr (.of_forall fun j => (excluded_probe h hh j hd).filter_mono hk)) hW q
    · intro R hR hfar
      have hf : ∀ᶠ r in ladder p, ∀ z ∈ R, (Mean.bare (a r) (b r)).site z ∈
          (ball (width ((clock r.1).val/8) (u r.2)) : Set Site)ᶜ :=
        eventually_curry_iff.mpr (.of_forall fun j =>
          ((excluded_tile h j).filter_mono hk).mono fun i hi z hz => hi z (hfar z hz))
      simpa only [Mean.bare_eq] using cost_bound hA hR hα hα'
        (hScale.mono fun _ hi => hi.bare_bound R) hf hW q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family
end
