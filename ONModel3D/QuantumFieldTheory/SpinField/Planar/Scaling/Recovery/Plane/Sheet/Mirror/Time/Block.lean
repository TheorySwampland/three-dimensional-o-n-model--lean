module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Slab

/-! A time-zero quantum insertion tested against opposite time half spaces.
The representative is read on the two layers starting at time zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper)
open Scaling.Equator.Loop.Time.Light.Plane (Whole)
open scoped ComplexInnerProductSpace

local notation "Config" => SpinConfiguration 2

def Bounded (F : Config → ℂ) : Prop := ∃ C : ℝ, ∀ σ, ‖F σ‖ ≤ C

theorem Bounded.mul {F G : Config → ℂ} (hF : Bounded F) (hG : Bounded G) :
    Bounded (fun σ => F σ * G σ) := by
  obtain ⟨C,hC⟩ := hF
  obtain ⟨D,hD⟩ := hG
  exact ⟨C*D,fun σ => (norm_mul _ _).trans_le
    (mul_le_mul (hC σ) (hD σ) (norm_nonneg _) ((norm_nonneg _).trans (hC σ)))⟩

theorem Bounded.comp {F : Config → ℂ} (hF : Bounded F) (g : Config → Config) : Bounded (F ∘ g) := by
  obtain ⟨C,hC⟩ := hF
  exact ⟨C,fun σ => hC (g σ)⟩

theorem bounded_memLp (ν : ProbabilityMeasure Config) {F : Config → ℂ}
    (hF : Measurable F) (hb : Bounded F) : MemLp F 2 ν.toMeasure := by
  obtain ⟨C,hC⟩ := hb
  exact MemLp.of_bound hF.aestronglyMeasurable C (.of_forall hC)

def readLp (ν : ProbabilityMeasure Config) (F : Config → ℂ) {A : Set Site}
    (hF : Measurable[observed 2 A] F) (hb : Bounded F) : Lp ℂ 2 ν.toMeasure :=
  (bounded_memLp ν (hF.mono (observed_le 2 A) le_rfl) hb).toLp F

theorem readLp_ae (ν : ProbabilityMeasure Config) (F : Config → ℂ) {A : Set Site}
    (hF : Measurable[observed 2 A] F) (hb : Bounded F) :
    ⇑(readLp ν F hF hb) =ᵐ[ν.toMeasure] F :=
  (bounded_memLp ν (hF.mono (observed_le 2 A) le_rfl) hb).coeFn_toLp

def project {ν : ProbabilityMeasure Config} (u : Lp ℂ 2 ν.toMeasure) : Whole ν :=
  (lpMeas ℂ ℂ face 2 ν.toMeasure).orthogonalProjectionOnto u

def Inserts {ν : ProbabilityMeasure Config} (_ : IsFreeBoundaryState betaChi ν)
    (Z : Config → ℂ) (T : Whole ν →L[ℂ] Whole ν) : Prop :=
  ∀ (U V : Config → ℂ) (hU : Measurable[observed 2 (lower 0 0)] U)
    (hV : Measurable[observed 2 (upper 0 1)] V) (bU : Bounded U) (bV : Bounded V),
    (∫ σ, star (U σ) * Z σ * V σ ∂ν.toMeasure) =
      ⟪project (readLp ν U hU bU),T (project (readLp ν V hV bV))⟫

structure Block {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (T : Whole ν →L[ℂ] Whole ν) where
  value : Config → ℂ
  measurable : Measurable[observed 2 (upper 0 0 ∩ lower 0 1)] value
  bounded : Bounded value
  inserts : Inserts hν value T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end
