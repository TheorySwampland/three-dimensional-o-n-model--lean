module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Exterior

/-! Translate the exterior magnetic word rather than differentiating
an approaching pair. The resulting curve of radial vectors is smooth,
and its vacuum component is exactly constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


open scoped ContDiff
open Insertion.Radial (external external_outer shift_spin exterior_ne spin state_smooth
  scale_smooth inv_injective pairing_right)

variable {n : ℕ} {y : Config 2 n} {l : Fin n → Fin 2} {a : Point 2}

def outside (K : Kernel 2) (Δ : ℝ) (l : Fin n → Fin 2) (y : Config 2 n) : Magnetic K Δ :=
  (∏ i, radius (inversion (y i)) ^ (2 * Δ)) •
    state (magneticExtension K) Δ l (inversion ∘ y)

def translate (y : Config 2 n) (a : Point 2) (t : ℝ) : Config 2 n :=
  fun i => y i - t • a

theorem translate_zero (y : Config 2 n) (a : Point 2) : translate y a 0 = y := by
  funext i
  simp [translate]

theorem translate_injective (hy : Function.Injective y) (a : Point 2) (t : ℝ) :
    Function.Injective (translate y a t) := fun _ _ e => hy (sub_left_inj.mp e)

theorem translate_exterior (ho : ∀ i, 1 < radius (y i)) (a : Point 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 1 < radius (translate y a t i) := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun t => radius (translate y a t i)) :=
    continuous_radius.comp (continuous_const.sub (continuous_id.smul continuous_const))
  exact (hc.tendsto 0).eventually_const_lt (by rw [translate_zero]; exact ho i)

theorem outside_eq (K : Kernel 2) (Δ : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (ho : ∀ i, 1 < radius (y i)) :
    outside K Δ l y = (external l hy ho).scale Δ •
      vector (magneticExtension K) Δ (external l hy ho) := by
  rw [outside, state, dite_eq_left (show Good (inversion ∘ y) from (external l hy ho).good)]
  rfl

theorem outside_smooth (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i))
    (a : Point 2) :
    ContDiffAt ℝ ∞ (fun t => outside K Δ l (translate y a t)) 0 := by
  let p (t : ℝ) := inversion ∘ translate y a t
  have hp : Good (p 0) := by
    unfold p
    rw [translate_zero]
    exact (external l hy ho).good
  have hd : ContDiffAt ℝ ∞ p 0 := by
    refine contDiffAt_pi.mpr fun i => ?_
    have hne : translate y a 0 i ≠ 0 := by
      rw [translate_zero]
      exact exterior_ne ho i
    have hinv : ContDiffAt ℝ ∞ inversion (translate y a 0 i) := UniqueCFT.Kelvin.inv_smooth hne
    exact hinv.comp (f := fun t => translate y a t i) 0
      (contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const))
  exact ((scale_smooth hp Δ Finset.univ).comp 0 hd).smul ((state_smooth hc l hp).comp 0 hd)

theorem outside_pair (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i)) (b : Word) :
    ⟪vector (magneticExtension K) Δ b, outside K Δ l y⟫ =
      K (b.length + n) (Fin.append b.label l) (Fin.append b.point y) := by
  rw [outside_eq _ _ _ hy ho, real_inner_smul_right, inner_vector hc, pairing_right hc,
    mul_inv_cancel_left₀ ((external l hy ho).scale_pos Δ).ne', external_outer]
  exact congrFun (magneticExtension_spin _ _ _) _

theorem magnetic_translate (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hy : Function.Injective y) (a : Point 2) (t : ℝ) :
    K n l (translate y a t) = K n l y := by
  have he := shift_spin hc l hy (-(t • a))
  simp only [spin, magneticExtension_spin] at he
  exact he

theorem vacuum_translate (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i))
    (a : Point 2) {t : ℝ} (ht : ∀ i, 1 < radius (translate y a t i)) :
    ⟪vacuum K Δ, outside K Δ l (translate y a t)⟫ = ⟪vacuum K Δ, outside K Δ l y⟫ := by
  have hd : Function.Injective (Fin.append emptyWord.point y) :=
    Fin.append_injective_iff.mpr ⟨emptyWord.distinct, hy, fun i => Fin.elim0 i⟩
  have he : Fin.append emptyWord.point (translate y a t) =
      translate (Fin.append emptyWord.point y) a t := by
    funext i
    cases i using Fin.addCases with
    | left j => exact Fin.elim0 j
    | right j => simp [translate]
  rw [vacuum, outside_pair hc _ (translate_injective hy a t) ht, outside_pair hc _ hy ho, he]
  exact magnetic_translate hc _ hd _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
