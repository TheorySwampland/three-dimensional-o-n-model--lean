module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Trace

/-! A negative perturbation parameter suffices to propagate a vanishing
response from dipoles to all neutral words. The price of the dipole term
can depend on all the fixed smooth windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {n : ℕ}

local notation "rad" => Thermal.Bond.width

open Thermal.Infrared.Correlation (tick tick_unit)
open Thermal.Dose.Neutral.Fourier (Cut)
open Equator.Rigid (Measured normalized_regular Growth normalizedLaw)
open Barrier.Compact (Retained)

variable {p : Ultrafilter ℕ} {d ρ K C : ℝ} {hS : IsRawField S} {hu : ∀ i, 0 < u i}
    {y : space Q Δ} {sc : Scales Q Δ} {Z : ℕ → space Q Δ}

variable {x : space Q (dimension f Q)}

theorem Reached.nonneg (hx : Reached ν hS f Q hu p d x)
    (hν : IsFreeBoundaryState betaChi ν) (hk : (p : Filter ℕ) ≤ atTop)
    (hh : 0 < gain Q) (q : Fin m → Bool) (hg : Valid g) (hp : ∀ i z, 0 ≤ g i z) :
    0 ≤ ⟪x,vectorize Q (dimension f Q) (item q hg)⟫_ℝ := by
  obtain ⟨B,hB,hr⟩ := represents ν hS f Q hh hu q hg hp
  have he := experiment hν u
  refine ge_of_tendsto (hx (item q hg)) (eventually_curry_iff.mpr ?_)
  refine Eventually.of_forall fun j => ?_
  filter_upwards [(he.active.and he.source).filter_mono hk,(hB j).filter_mono hk,
    (hr j).filter_mono hk] with i hi hj hz
  rw [reading,form,← sample_measure,response_table ν _ _ _ hz]
  exact mul_nonneg (Real.rpow_nonneg (tick_unit j).1.le _)
    (Finset.sum_nonneg fun k _ => mul_nonneg (hj k) (hi.2.nonneg hi.1 _))

def OneSided (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hu : ∀ i, 0 < u i) (p : Ultrafilter ℕ) (d : ℝ) : Prop :=
  ∀ k (a : Label (k+1)) (c : Cut a), ∀ {g : Fin (2*(k+1)+2) → RealTest}
    (hg : Valid g), (∀ i z, 0 ≤ g i z) → ∃ C D : ℝ, ∀ t : ℝ, 0 < t →
      ∀ᶠ r in ladder p, let R := fun A => reading ν hS f Q hu d A r
                       0 ≤ R (item c.rest.q (rest_valid c hg)) -
                         t * ((R (item a.q hg) + R (item c.other.q hg)) -
                          2*C * R (item c.pair.q (pair_valid c hg))) + t^2*D

private theorem slope {u v B : ℝ} (h : ∀ t : ℝ, 0 < t → 0 ≤ -t*(u+v)+t^2*B) :
    u+v ≤ 0 := by
  have hl : Tendsto (fun t : ℝ => t*B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const B)
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply le_of_mul_le_mul_left _ (show 0 < t from ht)
  nlinarith only [h t ht]

theorem Reached.silent (hx : Reached ν hS f Q hu p d x)
    (hν : IsFreeBoundaryState betaChi ν) (hk : (p : Filter ℕ) ≤ atTop)
    (hh : 0 < gain Q) (ho : OneSided ν hS f Q hu p d)
    (hz : Silent x 0) (k : ℕ) : Silent x k := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    intro a g hg hp
    obtain ⟨c⟩ := Thermal.Dose.Neutral.Fourier.cut a
    obtain ⟨C,D,hD⟩ := ho k a c hg hp
    have h₁ := hx.nonneg hν hk hh a.q hg hp
    have h₂ := hx.nonneg hν hk hh c.other.q hg hp
    have h₃ := ih c.rest (rest_valid c hg) (rest_nonneg c hp)
    have h₄ := hz c.pair (pair_valid c hg) (pair_nonneg c hp)
    let A := item a.q hg
    let B := item c.other.q hg
    let P := item c.pair.q (pair_valid c hg)
    let R := item c.rest.q (rest_valid c hg)
    have he : ⟪x,vectorize Q (dimension f Q) A⟫_ℝ +
        ⟪x,vectorize Q (dimension f Q) B⟫_ℝ ≤ 0 := by
      apply slope (B := D)
      intro t ht
      have ht' := ge_of_tendsto (((hx R).sub ((((hx A).add (hx B)).sub
        ((hx P).const_mul (2*C))).const_mul t)).add_const (t^2*D)) (hD t ht)
      simpa only [R,P,h₃,h₄,mul_zero,sub_zero,zero_sub,neg_mul] using ht'
    exact le_antisymm ((le_add_of_nonneg_right h₂).trans he) h₁

theorem Reached.detect (hx : Reached ν hS f Q hu p d x)
    (hν : IsFreeBoundaryState betaChi ν) (hk : (p : Filter ℕ) ≤ atTop)
    (hh : 0 < gain Q) (ho : OneSided ν hS f Q hu p d)
    (hG : Geometry (normalizedKernel Q) (dimension f Q))
    (hn : x ∈ Thermal.Dose.Leg.Insert.neutral (normalizedKernel Q) (dimension f Q))
    (hc : ⟪x,Thermal.Dose.Neutral.Dipole.vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0)
    (hz : ∀ a : Label 0, ⟪x,a.read (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0) :
    x = 0 :=
  Thermal.Dose.Neutral.Fourier.separate hc
    (fun k => (hx.silent hν hk hh ho (Word.silent hG.conformal hz) k).point hG.conformal) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
