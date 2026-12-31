module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy.Linear

/-! Magnetic words seen from an arbitrary real lattice observable.
Only its sign on two-copy tests and its normalized exterior prediction
are needed in addition to the weak readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory QFTInfra.Foundation
open Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Planar.Stress.Geometry
open Planar.Stress (magneticExtension)
open Planar.Stress.Shear.Net.Window (radial radial_eq)
open Planar.Stress.Multiple.Expansion.Window (Block Valid kelvin window)
open NonGaussian (betaChi)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open Angular.Response (observable Data probe Source)
open Angular.Response.Critical (spacing amplitude mean_reads spacing_zero excluded_probe excluded_tile)
open Angular.Response.Family (coefficient cost_bound sample_eq)
open Angular.Lattice (Angle DoubleAngle mean)
open Bond (Observable ball width)
open Bond.Single (vector)
open Dose.Leg (Geometry)
open Dose.Neutral.Replica (Square)
open Infrared.Correlation (tick tick_unit)
open Infrared.Moving (pairer pairer_apply)
open Infrared.Moving.Kelvin
open Wall.Read (clock Far gain vectorize)
open Wall.Read.Word (ladder item vectorize_item)
open Wall.Read.Word.Variable (Reached innerWall response response_pair response_eq sample_measure)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}
    {d : ℝ} {p : Ultrafilter ℕ} {X : ℕ → Observable} {n : ℕ}

def scaledRead (ν : Bond.State) (u : ℕ → ℕ) (X : ℕ → Observable)
    (d : ℝ) (r : ℕ × ℕ) : Angle →L[ℝ] ℝ :=
  pairer ν (coefficient ν u X d r • X r.2)

def rowData (ν : Bond.State) (S : LatticeFamily) (f : RealTest)
    (Q : FieldLaw 2) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i) (X : ℕ → Observable) (d : ℝ) :
    Data (ℕ × ℕ) :=
  ⟨fun r => probe (dimension f Q) Planar.Recovery.Layer.Match.Sphere.unit
      (spacing hu r) (amplitude ν S f Q hh hu r),
    fun _ => Angular.Lattice.scalar ν,scaledRead ν u X d,
    fun r => Infrared.Moving.Copy.pair ν (coefficient ν u X d r • X r.2)⟩

theorem scaledRead_eq (ν : Bond.State) (u : ℕ → ℕ) (X : ℕ → Observable)
    (d : ℝ) (r : ℕ × ℕ) (Z : Angle) :
    scaledRead ν u X d r Z = (tick r.1)^d * response ν (u r.2) (X r.2) (observable Z) := by
  rw [scaledRead,pairer_apply,Infrared.pairing,response_eq]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,coefficient,mul_assoc,integral_const_mul]

theorem square_price (hν : IsFreeBoundaryState betaChi ν) {L : ℝ}
    (hW : ∀ᶠ r in ladder p,
      (tick r.1)^d * ‖innerWall ν (clock r.1) (u r.2) (X r.2)‖ ≤ L) :
    ∀ᶠ r in ladder p, ∀ Z : Angle, Far (u r.2) (clock r.1) (observable Z) →
      (scaledRead ν u X d r Z)^2 ≤ L^2 * mean ν (Z*Z) := by
  filter_upwards [hW] with r hL Z hZ
  rw [scaledRead_eq,response_pair hν hZ]
  have habs : |(tick r.1)^d * ⟪innerWall ν (clock r.1) (u r.2) (X r.2),
      vector ν (observable Z)⟫_ℝ| ≤ L * ‖vector ν (observable Z)‖ := by
    have hn := Real.rpow_nonneg (tick_unit r.1).1.le d
    rw [abs_mul,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) hn).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hv : ‖vector ν (observable Z)‖^2 = mean ν (Z*Z) := by
    rw [← real_inner_self_eq_norm_sq,vector,ContinuousMap.inner_toLp]
    simp only [mean,observable,ContinuousMap.comp_apply,ContinuousMap.mul_apply,
      starRingEnd_apply,star_trivial]
    rfl
  simpa only [sq_abs,mul_pow,hv] using pow_le_pow_left₀ (abs_nonneg _) habs 2

private theorem trial_limit (hS : IsRawField S) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i)
    {x : Wall.Read.space Q (dimension f Q)}
    (hR : Reached ν hS f Q hu X p d x)
    (hK : Geometry (normalizedKernel Q) (dimension f Q)) (q : Fin n → Bool)
    {g : Fin n → RealTest} (hg : Valid g) :
    Tendsto (fun r => scaledRead ν u X d r
      (smear (spacing hu r) (amplitude ν S f Q hh hu r) q (kelvin (dimension f Q/2) ∘ g)))
      (ladder p) (𝓝 (∫ z, Angular.Response.moment x q z * Angular.Response.tensor g z)) := by
  let A := item q (massWindow_valid (dimension f Q) hg)
  rw [Infrared.Moving.Kelvin.moment hK.conformal x q hg]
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
  refine hL.congr fun r => ?_
  rw [scaledRead_eq,sample_eq hS hh hu q hg,sample_measure]
  rfl

theorem source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hh : 0 < gain Q)
    (hSign : ∀ᶠ i in p, ∀ B : DoubleAngle, Square B → Infrared.Moving.Copy.pair ν (X i) B ≤ 0)
    (g : Geometry (normalizedKernel Q) (dimension f Q))
    {x : Wall.Read.space Q (dimension f Q)}
    (hR : Reached ν hS f Q h.pos X p d x)
    (hL : ∃ L > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in p,
      (tick j)^d * ‖innerWall ν (clock j) (u i) (X i)‖ ≤ L) :
    Source (ladder p) (rowData ν S f Q hh h.pos X d) x := by
  obtain ⟨α,C,hα,hα',hC,hs⟩ := scale_bound hν hS hf hQ h hh
  obtain ⟨L,_,hWall⟩ := hL
  let a := spacing h.pos
  let b := amplitude ν S f Q hh h.pos
  have hA : Length.Return.Active ν := (Wall.Read.Word.experiment hν u).active.exists.choose_spec
  have hScale : ∀ᶠ r in ladder p, Mean.Scaled ν α C (a r) (b r) :=
    eventually_curry_iff.mpr (.of_forall fun j => (hs j).filter_mono hk)
  have ha : Tendsto (fun r => (a r).val) (ladder p) (𝓝 0) :=
    Tendsto.curry (.of_forall fun j =>
      (show Tendsto (fun i => (a (j,i)).val) atTop (𝓝 0) from spacing_zero h j).mono_left hk)
  have hW := square_price (u := u) (X := X) (d := d) (p := p) (L := L) hν
    (eventually_curry_iff.mpr hWall)
  refine ⟨fun i => Infrared.Moving.Copy.split ν _,?_,?_,?_⟩
  · refine eventually_curry_iff.mpr (.of_forall fun j => hSign.mono fun i hi B hB => ?_)
    change Infrared.Moving.Copy.pair ν (coefficient ν u X d (j,i) • X i) B ≤ 0
    rw [map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.rpow_nonneg (tick_unit _).1.le _) (inv_nonneg.mpr (norm_nonneg _))) (hi B hB)
  · intro U hU hd n q
    exact Mean.strong_curry (v := fun _ => ν) (r := a) (c := b) hk g hα hα' hC.le
      (.of_forall fun j => (hs j).mono fun _ hi => ⟨hA,hi⟩) hU hd q
      (.of_forall fun j => mean_reads hν hS hf h hh g j q)
  · intro U hU hd n q
    refine probed_any g ha (scaledRead ν u X d) q hU hd ?_ ?_
      (fun _ hg => trial_limit hS hh h.pos hR g q hg)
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

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
