module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Thermal

/-! The planar square of the residual is a quadratic polynomial
in the coefficient of the bond. Both cross terms are retained
with the orientation of the original dipole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}


open Stress.Fixed.Shell (mirror)
open Heated.Insertion (centered centered_continuous centered_depends)
open Truncate (Strong high high_pow high_nonneg)
open Detect (Row)

variable {G : Observable} {R s : ℕ} {β a B : ℝ}


open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Heat (cosine)
open Heated.Exterior (gridWord)
open Heated.Insertion (mark far)
open Tangent (edgePair bondWord)


def pegs (k : ℕ) : Fin (1+1) → Site := ![east k,-east k]

def opposite (k H : ℕ) := axisReflection 2 (2*H) ∘ pegs k

def edges (H : ℕ) (i : Fin 2) : LatticeBond := (far 0 H i,0)

def phase (x : Fin (1+1) → Site) : Observable := cosine (gridWord x)

def covariance (μ : Collision.State) (x y : Fin (1+1) → Site) : ℝ :=
  (∫ σ, phase x σ * phase y σ ∂μ.toMeasure) -
    (∫ σ, phase x σ ∂μ.toMeasure) * ∫ σ, phase y σ ∂μ.toMeasure

def product (μ : Collision.State) (X : Observable) (H : ℕ) :=
  ∫ σ, X σ * X (σ ∘ axisReflection 2 (2*H)) ∂μ.toMeasure

theorem phase_eq (x : Fin (1+1) → Site) :
    phase x = ⇑(cosine (dipole (x 0) (x 1))) := by
  rw [phase,gridWord,Heated.Exterior.signal,Fintype.prod_unique]
  rfl

private theorem expand {X Y U V : Observable}
    (hX : Continuous X) (hY : Continuous Y) (hU : Continuous U) (hV : Continuous V)
    (h₀ : (∫ σ, U σ ∂μ.toMeasure) = 0) (h₁ : (∫ σ, V σ ∂μ.toMeasure) = 0) (T a : ℝ) :
    let c := ∫ σ, X σ ∂μ.toMeasure
    (∫ σ, (T*(X σ-c)-a*U σ) * (T*(Y σ-c)-a*V σ) ∂μ.toMeasure) =
      T^2 * ((∫ σ, X σ * Y σ ∂μ.toMeasure) - c * ∫ σ, Y σ ∂μ.toMeasure) -
      T*a * ((∫ σ, U σ * Y σ ∂μ.toMeasure) + ∫ σ, V σ * X σ ∂μ.toMeasure) +
      a^2 * ∫ σ, U σ * V σ ∂μ.toMeasure := by
  intro c
  have hi {Z : Observable} (hZ : Continuous Z) : Integrable Z μ.toMeasure :=
    (IsBoundedObservable.of_continuous hZ).integrable _
  have he (σ) : (T*(X σ-c)-a*U σ) * (T*(Y σ-c)-a*V σ) =
      T^2 * (X σ * Y σ - c * Y σ - (c*X σ - c*c)) -
      T*a * (U σ * Y σ + V σ * X σ - c * (U σ + V σ)) +
      a^2 * (U σ * V σ) := by ring
  have ht := hi (hX.mul hY)
  have hy := (hi hY).const_mul c
  have hx := (hi hX).const_mul c
  have hc : Integrable (fun _ : SpinConfiguration 2 => c*c) μ.toMeasure := integrable_const _
  have ha := hi (hU.mul hY)
  have hb := hi (hV.mul hX)
  have hh := ((hi hU).add (hi hV)).const_mul c
  have hu := ((ht.sub hy).sub (hx.sub hc)).const_mul (T^2)
  have hv := ((ha.add hb).sub hh).const_mul (T*a)
  simp only [he]
  erw [integral_add (hu.sub hv) ((hi (hU.mul hV)).const_mul (a^2)),integral_sub hu hv,
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub (ht.sub hy) (hx.sub hc),integral_sub ht hy,integral_sub hx hc,
    integral_sub (ha.add hb) hh,integral_add ha hb]
  simp only [Pi.add_apply,Pi.mul_apply,integral_const_mul,integral_const,probReal_univ,one_smul,integral_add (hi hU) (hi hV),
    h₀,h₁,c]
  ring

theorem gram (hμ : Row β μ) (H : ℕ) (a : ℝ) :
    let P := Unit.p ν (pitch k)
    let T := P * gain ν S p k
    product μ (remove μ a (test ν S p μ k)) H =
      T^2 * covariance μ (pegs k) (opposite k H) -
      T*a * (bondWord μ (fun _ => edges H 0) (opposite k H) +
        bondWord μ (fun _ => edges H 1) (pegs k)) +
      a^2 * edgePair μ (edges H) := by
  intro P T
  have hx : phase (pegs k) = pulse k := by rw [phase_eq]; rfl
  have hy (σ : SpinConfiguration 2) :
      phase (opposite k H) σ = pulse k (σ ∘ axisReflection 2 (2*H)) := by
    rw [phase_eq]
    rfl
  have hu (σ : SpinConfiguration 2) :
      mark μ (fun _ => edges H 0) σ = reference μ σ := by
    change centered μ 0 (moveSpin 0 σ) = _
    rw [show moveSpin 0 σ = σ by funext i; simp [moveSpin]]
    rfl
  have hv (σ : SpinConfiguration 2) :
      mark μ (fun _ => edges H 1) σ = reference μ (σ ∘ axisReflection 2 (2*H)) :=
    (Heated.Insertion.mirror_square μ 0 H σ).symm
  have hz (j : Fin 2) : (∫ σ, mark μ (fun _ => edges H j) σ ∂μ.toMeasure) = 0 :=
    (hμ.integral_translate _ (centered_continuous μ 0).measurable).trans
      (Heated.Insertion.centered_mean μ 0)
  have h := expand (X := phase (pegs k)) (Y := phase (opposite k H))
    (cosine _).continuous (cosine _).continuous
    (Heated.Insertion.mark_continuous ..) (Heated.Insertion.mark_continuous ..)
    (hz 0) (hz 1) T a
  have he : product μ (remove μ a (test ν S p μ k)) H =
      ∫ σ, (T*(phase (pegs k) σ - ∫ τ, phase (pegs k) τ ∂μ.toMeasure) -
        a*mark μ (fun _ => edges H 0) σ) *
        (T*(phase (opposite k H) σ - ∫ τ, phase (pegs k) τ ∂μ.toMeasure) -
        a*mark μ (fun _ => edges H 1) σ) ∂μ.toMeasure := by
    simp only [product,remove,test,atom,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hx,hy,hu,hv]
    rfl
  exact he.trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
