module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Mirror

/-!
# Factorization of the magnetic two-insertion tests

Read the two inserted observables and each magnetic word on the same
mesh. The contour experiment is required only at generic offsets.
Continuity removes the exceptional coincidences before the continuum
identity is applied to the lattice limits.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Construction Construction.ContactGrid
open Construction.Response (mesh)
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Grading Motion
open Construction.Response (mesh_vanishing)

variable {W V : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    {A : Grading.Action W} {R : Grading.Action V} {B : Form V}
    {d δ c : ℝ} {m j : ℕ} {w : W}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {U U' : PointSource n} {x : ℕ → Site} {K : Kernel 2}

def point (y : Point 2) : Space := WithLp.toLp 2 y

theorem point_injective : Function.Injective point := fun _ _ e => congrArg WithLp.ofLp e

theorem point_image : point (PointSource.image (1/2)) = basis 2 := by
  rw [PointSource.image,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
  rfl

theorem admissible {ζ : Config 2 m} (hζ : Function.Injective ζ)
    (h₀ : ∀ i, ζ i ≠ 0) (hy : ∀ i, ζ i ≠ PointSource.image (1/2)) :
    Motion.Admissible (basis 2) (toChart (basis 2) ∘ (point ∘ ζ)) := by
  refine ⟨(to_injective _).comp (point_injective.comp hζ),fun i =>
    to_ne_zero (basis_unit _) (point_injective.ne (h₀ i)),fun i => to_ne_pole ?_⟩
  rw [← point_image]
  exact point_injective.ne (hy i)

def product (c : ℝ) (K : Kernel 2) (l : Fin m → Fin 2) (Y : Fin m → Space) : ℝ :=
  c * K m l (WithLp.ofLp ∘ Y)

/-- Continuum data for separated configurations. The upper limit F is
tested in physical coordinates. The normalization of the target word
contains the product of the chart weights only once. -/
def WordTest (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    {n : ℕ → ℕ} (U U' : PointSource n) (x : ℕ → Site) (c : ℝ) (K : Kernel 2)
    (A : Grading.Action W) (R : Grading.Action V) (B : Form V) (w : W) (d δ : ℝ) : Prop :=
  ∀ (k : ℕ) (l : Fin k → Fin 2), ∃ F : (Fin k → Space) → ℝ,
    (∀ ζ : Config 2 k, Function.Injective ζ → (∀ i, ζ i ≠ 0) →
      (∀ i, ζ i ≠ PointSource.image (1/2)) → ∀ ξ : ℕ → Fin k → Site,
      Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 ζ) →
      Tendsto (fun j => ∫ σ, U.X j σ *
        U'.X j (QFTInfra.Lattice.MaximalCorrelation.translate (x j) σ) *
        spinWord z (mesh (n j)) l (ξ j) σ ∂ν.toMeasure) atTop (𝓝 (F (point ∘ ζ)))) ∧
    (∀ a, Motion.Admissible (basis 2) a → ContinuousAt (fun y => F (fromChart (basis 2) ∘ y) -
      product c K l (fromChart (basis 2) ∘ y)) a) ∧
    ∀ a, Motion.Admissible (basis 2) a → Motion.Generic (basis 2) a →
      Nonempty (Motion.Trial A R B w d δ F a
        (Motion.weights (basis 2) δ a * product c K l (fromChart (basis 2) ∘ a)))

theorem WordTest.factor (ht : WordTest ν z U U' x c K A R B w d δ)
    (hk : ∀ k, HasSpinKernelLimit ν z K k) (hn : Tendsto n atTop atTop)
    (h : A.Law) (hnil : Shift.Nil (A.K 2)) (hp : A.Primary d w)
    (hf : Floor R) (hb : R.Radial B) (hr : R.Law) (hδ : 1/2 < δ) (hδ' : δ < 1)
    (he : Endpoint j d) (hs : A.Spin j w) (hl : A.laplace w = 0) :
    PairFactor ν z U U' x (PointSource.image (1/2)) c := by
  intro k l ζ hζ h₀ hy ξ hξ
  obtain ⟨F,hF,hc,hT⟩ := ht k l
  have ha := admissible hζ h₀ hy
  have heq := Motion.word_eq h hnil hp hf hb hr hδ hδ' he hs hl (hc _ ha) ha hT
  have he' : F (point ∘ ζ) = c * K k l ζ := by
    have hz : fromChart (basis 2) ∘ (toChart (basis 2) ∘ (point ∘ ζ)) = point ∘ ζ :=
      funext fun i => from_to _ _
    rw [hz] at heq
    exact heq
  have h₁ := hF ζ hζ h₀ hy ξ hξ
  have h₂ : Tendsto (fun j => ∫ σ, spinWord z (mesh (n j)) l (ξ j) σ ∂ν.toMeasure)
      atTop (𝓝 (K k l ζ)) := by
    simpa only [spinWord,Finset.prod_mul_distrib,Fin.prod_const,integral_const_mul,
      spinMoment,Function.comp_apply] using!
      hk k l ζ hζ (mesh ∘ n) (mesh_vanishing.comp hn) ξ hξ
  rw [he'] at h₁
  simpa only [sub_self] using h₁.sub (h₂.const_mul c)

/-- The degree filtrations give nilpotence, the radial form in the
original space, and the lower spectrum bound in the enlarged space. -/
theorem WordTest.from_scaling
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)}
    (ht : WordTest ν z U U' x c K A R B w d δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K δ) (hn : Tendsto n atTop atTop)
    {b : Form W} {L : ℝ → Submodule ℝ W} {L' : ℝ → Submodule ℝ V}
    (ha : A.Law) (hp : A.Plane b) (hu : A.Levels L) (hc : ∀ v, ∃ p, v ∈ L p)
    (hr : R.Law) (hb : R.Radial B) (hv : R.Levels L') (hc' : ∀ v, ∃ p, v ∈ L' p)
    (he : Endpoint j d) (hw : A.Primary d w) (hs : A.Spin j w) :
    PairFactor ν z U U' x (PointSource.image (1/2)) c :=
  ht.factor (spinKernelLimit_of_conformal hν hS h) hn ha (hu.nil hc 2) hw
    (floor_of_levels hb hr hv hc') hb hr h.lower (by linarith [h.upper]) he hs
    (he.free (hp.radial ha (hu.nil hc 2)) ha hw hs)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
