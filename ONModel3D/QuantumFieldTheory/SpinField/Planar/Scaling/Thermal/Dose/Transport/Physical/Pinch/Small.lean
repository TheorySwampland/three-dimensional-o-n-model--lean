module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Reset.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Projection
import Mathlib.Tactic.Positivity

/-! Uniform estimates for nonnegative matrix entries give estimates on every local
projection after a further reduction of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (nested nested_le Hilbert localNet origin realize observe observe_inner InRect)
open Equator.Rigid.Special.Axis.Purity.Insert (portion portion_fit portion_localized)
open Ultra (Space operator operators)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "N" => localNet hν (nested_le U hW) ht
local notation "Ω" => origin hν (nested_le U hW) ht
local notation "J" => realize hν (nested_le U hW) ht
local notation "V" => nested U W
local notation "O" => observe hν (nested_le U hW) ht

/-- Only diagonal matrix elements of nonnegative lattice kernels are needed. -/
def Fades (κ : H →L[ℂ] H) : Prop :=
  ∀ ε > (0:ℝ), ∃ r, 0 < r ∧ ∀ (B : Patch) (X : operators Wave.Layer),
    InRect V t (Metric.ball 0 r) B → Bright V B X → (∀ p, ‖X.val p‖ ≤ 1) →
      ∀ x, ‖x‖ ≤ 1 → ‖⟪κ x, O X (κ x)⟫_ℂ - ⟪Ω, O X Ω⟫_ℂ * ⟪κ x, κ x⟫_ℂ‖ ≤ ε

/-- A local projection nearly annihilating the vacuum nearly annihilates every
heated vector. The disk radius is independent of the projection. -/
theorem small {κ : H →L[ℂ] H} (hk : ∀ x, ‖κ x‖ ≤ ‖x‖) (hf : Fades hν hW ht κ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s, 0 < s ∧ ∀ Q ∈ N (Metric.ball 0 s), IsStarProjection Q →
      ∀ x, ‖x‖ ≤ 1 → ‖Q (κ x)‖ ≤ ‖Q Ω‖ + 4 * δ := by
  classical
  obtain ⟨r,hr,hf⟩ := hf (δ ^ 2) (by positivity)
  obtain ⟨s,hs,B,P,hB,hP,hK,hnear,hk'⟩ := screen hν (nested_le U hW) ht hr hδ
  refine ⟨s,hs,fun Q hQ hq x hx => ?_⟩
  have hflat {A : Space V Wave.Layer →L[ℂ] Space V Wave.Layer} (ha : Kernel V B A) :
      Flat (J Ω) (J (κ x)) δ A := by
    obtain ⟨X,hX,hn,rfl⟩ := ha
    rw [Flat,← observe_inner,← observe_inner,(J).inner_map_map]
    exact hf B X hB hX hn x hx
  obtain ⟨X,hX,hn,he⟩ := projection_lift (nested_le U hW)
    (.of_forall (portion_fit t (Metric.ball 0 s))) (portion_localized hν hW ht Metric.isOpen_ball)
    hQ hq {Ω,κ x}
  have h₁ : ‖J Ω‖ = 1 := (J).norm_map _ |>.trans (Plane.origin_norm ..)
  have h₂ : ‖J (κ x)‖ ≤ 1 := ((J).norm_map _).trans_le ((hk x).trans hx)
  have h₃ : ‖operator V X‖ ≤ 1 := Ultra.norm_operator V zero_le_one (.of_forall hn)
  have h₄ := estimate hδ h₁ h₂ hP hnear h₃ (hflat hK) (hflat (hk' X hX hn))
  rwa [he (κ x) (by simp),he Ω (by simp),(J).norm_map,(J).norm_map] at h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch
end
