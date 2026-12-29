module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Shape
import Mathlib.Tactic.Ring

/-! The active child factors separate the signed motion and the
transported scalar correction from the uniform-row contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics
open Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {L l m : ℕ} {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest}
    {c : Spacing} {b : Law A} {e : Tag.Gain} {freq : ℝ}

def uniformFactor (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
    (Q : Sensor (A × Tag.Bits) 0 l) (j : ↥(box m)) (a : A × Tag.Bits) (σ : Ω) : ℝ :=
  (Fintype.card (A × Tag.Bits):ℝ)⁻¹ * ∑ y, factor K Q j y a σ

def childMotion (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest) (c : Spacing)
    (ψ : RealTest) (b : Law A) (e : Tag.Gain) (freq : ℝ)
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits)) (L n : ℕ) (j : ↥(box m))
    (σ : Ω) (a : A × Tag.Bits) : ℝ :=
  Flow.motion ν S p c ψ b e freq K L n j.val
    (StatisticalMechanics.shift (Block.center 0 (radius m L n) j.val) σ) a

theorem remainder_active (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (z t : ℝ)
    (Q : Sensor (A × Tag.Bits) 0 l) (V : Ω → Site → A × Tag.Bits → ℝ)
    (C : Ω → A × Tag.Bits → ℝ) (σ : Ω) (a : A × Tag.Bits)
    (hz : ∀ j : ↥(box m), ∑ y, difference l V C σ j.val y = 0) :
    let K := Mask.update ψ f R e freq g m z t
    remainder K Q V C σ a =
      ∑ j ∈ active ψ f g m, ∑ y, difference l V C σ j.val y * factor K Q j y a σ := by
  intro K
  unfold remainder
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
    inactive_zero ψ f R e freq g z t hj Q (difference l V C σ j.val) (hz j) a σ

theorem forcing_balance (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) (hl : 1 ≤ L)
    (ht : 0 < probeNorm ν S p (Speed.spacing (Real.log (width L))))
    (f : I → RealTest) (R : Tag.Vector I → Law A) (g : J → RealTest) (z t : ℝ)
    (B : ℕ → Observable) (U : ↥(box m) → Observable) (n : ℕ) (σ : Ω) (a : A × Tag.Bits) :
    let K := Mask.update ψ f R e freq g m z t
    let P := source ν hS p c hψ b e freq hl
    let V := start ν S p c ψ b e freq L
    let Q := Gain.stages P m K n
    let W := Gain.stages P m K (n+1)
    let τ (j : ↥(box m)) := StatisticalMechanics.shift (Block.center 0 (radius m L n) j.val) σ
    let d₀ := (Fintype.card (A × Tag.Bits):ℝ)⁻¹
    let M j := childMotion ν S p c ψ b e freq K L n j σ
    forcing P K V B n σ a =
      (∑ j ∈ active ψ f g m, ∑ y,
        (M j y - U j (τ j) * (Q.read σ j.val).mass y) * factor K Q j y a σ) +
      ((∑ j ∈ active ψ f g m, (B n (τ j) + U j (τ j))) - B (n+1) σ) * (W.read σ 0).mass a +
      d₀ * B (n+1) σ -
        ∑ j ∈ active ψ f g m, B n (τ j) * uniformFactor K Q j a σ := by
  intro K P V Q W τ d₀ M
  let w := (W.read σ 0).mass a
  let F (j : ↥(box m)) (y : A × Tag.Bits) := factor K Q j y a σ
  let mass (j : ↥(box m)) (y : A × Tag.Bits) := (Q.read σ j.val).mass y
  let G (j : ↥(box m)) := ∑ y, (M j y - U j (τ j) * mass j y) * F j y
  have hK : ∀ i, K i = K 0 := fun _ => rfl
  have hdiff (j : ↥(box m)) (y : A × Tag.Bits) :
      difference (radius m L n) (velocity P K V n) (adjusted P K V B n) σ j.val y =
        M j y + B n (τ j) * (mass j y - d₀) :=
    difference_motion hS hψ hl K hK B n σ j.val y
  have hmean (j : ↥(box m)) (r : ℝ) : ∑ y, r * (mass j y * F j y) = r * w := by
    rw [← Finset.mul_sum]
    exact congrArg (r * ·) (factor_mean K Q j a σ)
  have huniform (j : ↥(box m)) (r : ℝ) :
      ∑ y, r * (d₀ * F j y) = r * uniformFactor K Q j a σ := by
    simp only [uniformFactor,d₀,F,Finset.mul_sum]
  have hchild (j : ↥(box m)) :
      (∑ y, difference (radius m L n) (velocity P K V n) (adjusted P K V B n) σ j.val y *
        F j y) = G j + (B n (τ j) + U j (τ j)) * w - B n (τ j) * uniformFactor K Q j a σ := by
    have hterm (y : A × Tag.Bits) :
        (M j y + B n (τ j) * (mass j y - d₀)) * F j y =
          (M j y - U j (τ j) * mass j y) * F j y +
            (B n (τ j) + U j (τ j)) * (mass j y * F j y) - B n (τ j) * (d₀ * F j y) := by
      ring
    simp_rw [hdiff,hterm]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hmean,huniform]
  have hactive :
      remainder K Q (velocity P K V n) (adjusted P K V B n) σ a =
        ∑ j ∈ active ψ f g m, ∑ y,
          difference (radius m L n) (velocity P K V n) (adjusted P K V B n) σ j.val y * F j y :=
    remainder_active ψ f R e freq g z t Q (velocity P K V n) (adjusted P K V B n) σ a
      (fun j => difference_zero hS hψ hl K ht B n σ j.val)
  unfold forcing
  rw [hactive]
  simp_rw [hchild]
  change (∑ j ∈ active ψ f g m,
      (G j + (B n (τ j) + U j (τ j)) * w - B n (τ j) * uniformFactor K Q j a σ)) -
      B (n+1) σ * (w - d₀) =
    (∑ j ∈ active ψ f g m, G j) +
      ((∑ j ∈ active ψ f g m, (B n (τ j) + U j (τ j))) - B (n+1) σ) * w +
      d₀ * B (n+1) σ - ∑ j ∈ active ψ f g m, B n (τ j) * uniformFactor K Q j a σ
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
