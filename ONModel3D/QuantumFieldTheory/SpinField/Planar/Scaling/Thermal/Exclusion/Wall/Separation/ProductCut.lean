module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ExteriorCell

/-! One angular comparison from fixed exterior tests. Only the
sector weak-zero criterion involves moving signed readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology
open QFTInfra.Foundation
open Recovery (location)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {U : Ultrafilter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {L B H J R K T : ι → Set Site} {Ω : Type*} [MeasurableSpace Ω]
  {Γ : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Zero Γ]
  {P : ι → Γ → Pair} {M : ProbabilityMeasure Ω} {A : Γ → ProbabilityMeasure Ω}
  {E : Γ → Set (Point 2)} {D : Γ → ι → Set Site} {z : Ω → Field 2}

def OneCut.of_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j (U : Filter ι) atTop)
    (hl : ∀ᶠ i in (U : Filter ι), Layer (T i) (L i) (B i) (H i) (J i) (K i))
    (hr : Recovers h (U : Filter ι) j t J R)
    (hu : ∀ k, Trial h (U : Filter ι) j t L B K T (fun i => P i k))
    (hc : ∀ k, Dominates (U : Filter ι) T (fun i => replaced (H i) (J i))
      (fun i => (inserted P i k).toMeasure))
    {x : Ω → Channel h (U : Filter ι) j t L → ℝ}
    (hx : Measurable x) (hz : Measurable z) (hq : M.toMeasure.map z = Q.toMeasure)
    (hf : ∀ F, FixedJoint h (U : Filter ι) j
      (fun i => predictOld (J i) ((complete h (U : Filter ι) j t hS L).score F i))
      M z (fun ω => F.read (x ω)))
    (ha : ∀ k, (A k).toMeasure.map z ≪ Q.toMeasure)
    (hb : ∀ k, ∀ᶠ i in (U : Filter ι), B i ⊆ D k i ∧
      location (Window.mesh h (j i)) ⁻¹' E k ⊆ D k i)
    (he : ∀ k, Exposure h (U : Filter ι) j B (E k))
    (ht : ∀ k, FixedExterior h (U : Filter ι) j (complete h (U : Filter ι) j t hS L)
      (E k) (fun i => (inserted P i k).toMeasure) (A k) x z)
    (hd : ∀ k, Discards h (U : Filter ι) j (complete h (U : Filter ι) j t hS L)
      (D k) (fun i => (inserted P i k).toMeasure))
    (hm : ∀ e, MeasurableSet e → (∀ k, (A k).toMeasure e = 0) → M.toMeasure e = 0) :
    OneCut h (U : Filter ι) j t hS T H J P Ω where
  L := L
  B := B
  K := K
  R := R
  layer := hl
  ring := hr
  trial := hu
  direct := hc
  base := M
  sector := A
  face := x
  measurable := hx
  products := Shared.of_fixed hν hS hj hx hz (complete_on hS)
    (hl.mono fun _ hi => ⟨hi.inside.le,hi.retain⟩) hr hq hf ha hb he ht hd
  cover := hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
