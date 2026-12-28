module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Detector

/-! The family may consist of regularized measurements.
Pointwise cosine words need only belong to the closed cone.
Their indices, sign partners and vacuum entries are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Leg (Magnetic Geometry)
open Uniqueness.Rank.Radial hiding step
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {m k : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : FieldLaw 2} {μ : Spectrum}

structure Source (K : Kernel 2) (Δ d : ℝ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  place : E →ₗᵢ[ℝ] Magnetic K Δ
  spin : ∀ x, place x ∈ Leg.Insert.neutral K Δ
  center : ∀ x, ⟪place x,Dipole.vacuum K Δ⟫_ℝ = 0
  family : Set E
  projected : Projection family
  stable : ∀ i : Fin 3, ∀ x ∈ family, ∃ y ∈ family, place y = Leg.flip K Δ i (place x)
  inside : ∀ k (a : Label k), Label.project place k a ∈ generated family
  insert : ∀ k (a : Label (k+1)) (c : Cut a), c.Trial place (generated family)
  smooth : ∀ i n b, Nonempty
    (Replica.Smooth (generated family) family (Leg.Insert.matrix place d i n b))

variable [FiniteDimensional ℝ E] (A : Source K Δ d E)

def points (J : E →ₗᵢ[ℝ] Magnetic K Δ) : Set E :=
  {x | ∃ k, ∃ a : Label k, Label.project J k a = x}

theorem Source.total : Submodule.span ℝ (points A.place) = ⊤ :=
  total_of_orthogonal (Label.project A.place) (Fourier.total A.place A.spin A.center)

theorem Source.spans : Submodule.span ℝ A.family = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  have hz : ∀ y ∈ A.family, ⟪x,y⟫_ℝ = 0 := fun y hy =>
    (real_inner_comm _ _).trans (hx y (Submodule.subset_span hy))
  have hp : Dual (generated A.family) x := (generates A.family).test x
    (fun y hy => (hz y hy).ge)
  have hn : Dual (generated A.family) (-x) := (generates A.family).test (-x)
    (fun y hy => by rw [inner_neg_left,hz y hy,neg_zero])
  refine Fourier.total A.place A.spin A.center x fun k a => ?_
  have hh := hn _ (A.inside k a)
  rw [inner_neg_left] at hh
  exact le_antisymm (neg_nonneg.mp hh) (hp _ (A.inside k a))

theorem Source.acute : Acute (generated A.family) := A.projected.acute (generates A.family)

open NonGaussian.Pairing (WordBound)

variable {L : Bond.Line Q} {e : ℝ} (r : Bond.Radial Q Δ μ)
    (h : Geometry r.K Δ) (hw : WordBound Q) (hd : L.Dimension e) (hu : L.Dominates μ)
    (B : Source r.K Δ d E) (he : ∀ x, Eigen (magneticExtension r.K) Δ d (B.place x))
    (hl : d ≤ e)
include h hw hd hu he hl

theorem Source.visible {x : E} (hx : Dual (generated B.family) x) (hn : x ≠ 0) :
    ⟪x,Dipole.source B.place⟫_ℝ ≠ 0 := by
  intro hz
  have h₀ (a : Label 0) : ⟪x,Label.project B.place 0 a⟫_ℝ = 0 := by
    rw [initial r h hw hd hu hl B.place he B.center,real_inner_smul_right,hz,mul_zero]
  apply hn
  refine Fourier.total B.place B.spin B.center x fun k a => ?_
  induction k with
  | zero => exact h₀ _
  | succ k ih =>
    obtain ⟨c⟩ := cut a
    exact c.step B.place h (B.insert k a c) B.inside hx (ih c.rest) (h₀ c.pair)

theorem Source.nonzero [Nontrivial E] : Dipole.source B.place ≠ 0 := by
  intro hz
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  apply hx
  refine Fourier.total B.place B.spin B.center x fun k a => ?_
  have hu' : Label.project B.place k a = 0 := by
    by_contra hn
    apply B.visible r h hw hd hu he hl (B.acute _ (B.inside k a)) hn
    rw [hz,inner_zero_right]
  rw [hu',inner_zero_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end
