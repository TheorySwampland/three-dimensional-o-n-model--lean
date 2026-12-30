module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Alphabet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Average
import Mathlib.Tactic.Abel

/-! Fourier averaging in a stable algebra gives the complex extension of
a single block shift. The sign comes from acting on the input leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Motion)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Modular (Cyclic)
open Thermal.Exclusion.Detection.Positive.Cross.Block (Grading)

namespace Alphabet

variable [CompleteSpace H] {G : Subgroup (Motion H)} {Γ : Type} [AddCommGroup Γ] (A : Alphabet G Γ)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (B : Grading Γ E) (V : E →L[ℝ] H)
    (hv : ∀ i x, Has (A.tag i) (V (B.part i x)))

include hv

omit [CompleteSpace H] in
theorem coefficient {i : Γ} {x : H} (hx : Has (A.tag i) x) (y : E) :
    ⟪x,V y⟫_ℂ = ⟪x,V (B.part i y)⟫_ℂ := by
  have hs := (innerSL ℂ x).hasSum (V.hasSum (B.sum y))
  exact hs.unique (hasSum_single i (fun j hj => A.orthogonal hx (hv j y) hj.symm))

private theorem select_part (b : Γ) (T : E →L[ℝ] E) (Y Z : H →L[ℂ] H)
    (hy : ∀ x, V (T x) = Y (V x)) (hz : Acts (A.tag (-b)) Z)
    (he : ∀ x y : H, (∀ u : G, ⟪x,u.val.conjStarAlgEquiv Y y⟫_ℂ =
      (A.tag (-b)).val u * ⟪x,Y y⟫_ℂ) → ⟪x,Z y⟫_ℂ = ⟪x,Y y⟫_ℂ)
    (i : Γ) (x : E) : V (B.select b T (B.part i x)) = Z (V (B.part i x)) := by
  rw [B.input_sub]
  let y := B.part i x
  have hw : Has (A.tag (i-b)) (Z (V y)) := by
    rw [show i-b = -b+i by abel,A.add]
    exact hz.apply (hv i x)
  let z := V (B.part (i-b) (T y)) - Z (V y)
  have htag : Has (A.tag (i-b)) z := by
    intro u
    unfold z
    rw [map_sub,hv _ _ u,hw u,smul_sub]
  have hf : ⟪z,Z (V y)⟫_ℂ = ⟪z,Y (V y)⟫_ℂ := by
    refine he _ _ fun u => ?_
    rw [element htag (hv i x),A.ratio,show i-b-i = -b by abel]
  rw [← hy,A.coefficient B V hv htag] at hf
  have hn : ⟪z,z⟫_ℂ = 0 := by
    change ⟪z,V (B.part (i-b) (T y)) - Z (V y)⟫_ℂ = _
    rw [inner_sub_right,hf,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hn)

theorem select_mem {Ω : H} {N : VonNeumannAlgebra H}
    (hd : ∀ u v : G, Commute u.val v.val)
    (hc : ∀ x : H, IsCompact (closure (Set.range fun u : G => u.val x)))
    (hΩ : ∀ u : G, u.val Ω = Ω) (hN : Cyclic N.commutant Ω)
    (hm : ∀ u : G, conjugate u.val N ≤ N)
    {T : E →L[ℝ] E} {Y : H →L[ℂ] H} (hY : Y ∈ N)
    (hy : ∀ x, V (T x) = Y (V x)) (b : Γ) :
    ∃ Z ∈ N, ∀ x, V (B.select b T x) = Z (V x) := by
  obtain ⟨Z,hZ,hz,he⟩ := character_average G hd hc hΩ hN hm (A.tag (-b)).val
    (A.tag (-b)).property.1 (A.tag (-b)).property.2 Y hY
  refine ⟨Z,hZ,fun x => ?_⟩
  have h₁ := V.hasSum ((B.select b T).hasSum (B.sum x))
  have h₂ := Z.hasSum (V.hasSum (B.sum x))
  exact h₁.unique (h₂.congr_fun fun i => A.select_part B V hv b T Y Z hy hz he i x)

end Alphabet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
