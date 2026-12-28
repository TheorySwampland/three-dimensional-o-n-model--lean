module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Center
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-!
# Individual sign symmetries of the two real spin components
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open StatisticalMechanics.PhaseDiagram
open Critical.AxialComparison (bySign)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Mesh.Grid (centered)
open Displacement.Report (wall)

/-- Each real component may be negated independently. -/
def Internal (X : Observable) : Prop :=
  ∀ (e : Fin 2 → Bool) (σ τ : SpinConfiguration 2),
    (∀ (x : Site) (i : Fin 2), (τ x).val i = if e i then -(σ x).val i else (σ x).val i) →
    X τ = X σ

theorem Internal.fixed (hX : Internal X) :
    ∀ O ∈ Odd.Parity.signs, ∀ σ τ : SpinConfiguration 2,
      (∀ x, (τ x).val = O (σ x).val) → X τ = X σ := by
  rintro O ⟨e,he⟩ σ τ h
  exact hX e σ τ fun x i => by rw [h]; exact he _ _

theorem Internal.signed (hX : Internal X) : Even.Signed X := by
  constructor
  · intro ω
    apply hX (fun _ => true)
    intro x i
    have he : XY.point (rotateConfig (XY.spinMul (-1)) ω x) = -XY.point (ω x) :=
      (XY.point_rotate _ _).trans (neg_one_mul _)
    fin_cases i
    · change _ = -(ω x).val 0
      exact (Residence.re_point _).symm.trans (by rw [he, ← Residence.re_point]; simp [XY.re])
    · change _ = -(ω x).val 1
      exact (Harmonic.Magnetic.im_point _).symm.trans
        (by rw [he, ← Harmonic.Magnetic.im_point]; simp [XY.im])

  · intro ω
    apply hX (fun i => decide (i = 1))
    intro x i
    have he : XY.point (rotateConfig XY.spinConjugation ω x) = (XY.point (ω x))⁻¹ :=
      XY.point_conjugation _
    fin_cases i
    · change _ = (ω x).val 0
      exact (Residence.re_point _).symm.trans (by rw [he, ← Residence.re_point]; simp [XY.re])
    · change _ = -(ω x).val 1
      exact (Harmonic.Magnetic.im_point _).symm.trans
        (by rw [he, ← Harmonic.Magnetic.im_point]; simp [XY.im])

theorem Internal.mul (hX : Internal X) (hY : Internal Y) : Internal (X * Y) :=
  fun e σ τ h => congrArg₂ (· * ·) (hX e σ τ h) (hY e σ τ h)

theorem Internal.center (hX : Internal X) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Internal (centered ν X) :=
  fun e σ τ h => congrArg (· - ∫ ω, X ω ∂ν.toMeasure) (hX e σ τ h)

theorem Internal.reindex (hX : Internal X) (f : Site → Site) :
    Internal (fun ω => X (ω ∘ f)) :=
  fun e σ τ h => hX e (σ ∘ f) (τ ∘ f) (fun x => h (f x))

theorem Internal.shift (hX : Internal X) (x : Site) : Internal (shift x X) :=
  hX.reindex (x + ·)

theorem Internal.skew (hX : Internal X) : Internal (skew X) :=
  fun e σ τ h => congrArg₂ (· - ·) (hX e σ τ h) (hX.reindex M e σ τ h)

def signs (e : Fin 2 → Bool) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 => bySign (!(e i))

theorem signs_apply (e : Fin 2 → Bool) (v : SpinSpace 2) (i : Fin 2) :
    signs e v i = if e i then -v i else v i := by
  change bySign (!(e i)) _ = _
  cases e i <;> simp [bySign] <;> rfl

theorem Internal.wall (hX : Internal X) (hm : Measurable X) (s : ℕ) :
    Internal (wall s X) := by
  intro e σ τ h
  have he : τ = rotateConfig (signs e) σ := by
    funext x
    apply Subtype.ext
    ext i
    exact (h x i).trans (signs_apply e _ _).symm
  rw [he, Report.wall, gibbsAverage_finite hm, gibbsAverage_finite hm]
  change finiteExpectation betaChi (box (s-1)) (signs e ∘ (fun x => (σ x).val))
    (fun η => X (fillRegion _ (rotateConfig (signs e) σ) η)) = _
  rw [rotate_expectation]
  apply congrArg (finiteExpectation _ _ _)
  funext η
  rw [rotate_fill]
  exact hX e _ _ fun _ i => signs_apply e _ i

theorem window_internal (ν : ProbabilityMeasure (SpinConfiguration 2)) (r a : ℕ) (i : Fin 2) :
    Internal ((window ν r i)^(2*a)) := by
  intro e σ τ h
  have he : window ν r i τ = if e i then -window ν r i σ else window ν r i σ := by
    unfold window Signal.field
    cases hi : e i <;> simp [h,hi,Finset.sum_neg_distrib]
  rw [Pi.pow_apply, Pi.pow_apply, he]
  split
  · rw [pow_mul, neg_sq, pow_mul]
  · rfl

theorem side_internal (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a : ℕ) (i : Fin 2) :
    Internal ((side ν r l i)^(2*a)) := (window_internal ν r a i).shift _

theorem pair_internal (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :
    Internal (pair ν r l (2*a) (2*b)) :=
  (side_internal ν r l a 0).mul (side_internal ν r l b 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
