module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Project the deterministic input to the masked channel. The
error of a difference is relative to the squared variation of its
two readers. The error of a single reader is absolute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Selection.Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Sphere (Row remainder)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {P Q : Reader (A × Tag.Bits)} {ψ : RealTest} {f : I → RealTest} {g : J → RealTest}
    {μ : FieldLaw 2} {Δ h ζ lo hi M ξ η : ℝ} {m : ℕ}

def Square (μ : FieldLaw 2) (X : Field 2 → ℝ) (D : ℝ) : Prop :=
  Measurable X ∧ Integrable (fun ω => X ω ^ 2) μ.toMeasure ∧ (∫ ω, X ω ^ 2 ∂μ.toMeasure) ≤ D

private theorem entry {X : Row} {w : Site → ℝ} {z D : ℝ}
    {F : Field 2 → ℝ} (hc : Stress.ConformalLaw μ h) (hX : X.square μ)
    (he : ∀ ω, F ω = ∑ i ∈ box m, w i * (z * (X.translate Δ (embed i)).apply ω))
    (hd : (∫ ω, (∑ i ∈ box m, w i * (z * (X.translate Δ (embed i)).apply ω))^2 ∂μ.toMeasure) ≤ D) :
    Square μ F D := by
  unfold Square
  rw [show F = _ from funext he]
  refine ⟨Finset.measurable_sum _ fun i _ =>
    (((X.translate Δ (embed i)).continuous_apply.measurable).const_mul _).const_mul _,?_,hd⟩
  have hx : MemLp X.apply 2 μ.toMeasure :=
    (memLp_two_iff_integrable_sq X.continuous_apply.aestronglyMeasurable).mpr hX
  simp only [translated]
  have hs := memLp_finsetSum (box m) fun i _ =>
    ((hx.comp_measurePreserving (Meet.Restart.preserving hc i)).const_mul z).const_mul (w i)
  exact (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs

set_option maxHeartbeats 1600000 in
theorem entries (hζ : 0 < ζ) (hl : 0 ≤ Δ+ζ) (hu : Δ+ζ ≤ 1)
    (hlo : 0 < lo) (hi : ℝ) (hM : 0 ≤ M) (hξ : 0 < ξ) (hη : 0 < η)
    (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
      ∀ {μ : FieldLaw 2} {h δ : ℝ} {U : Reader (A × Tag.Bits)}
        {φ : Group3 →* Equiv.Perm (A × Tag.Bits)},
        Stress.ConformalLaw μ h → Sphere.Positive μ h →
        Profile μ h (Δ+ζ) φ U δ lo hi M →
        ∀ P Q, FiniteReadout φ P → FiniteReadout φ Q → Near μ U δ P → Near μ U δ Q →
        let E := ∫ ω, Variation (signed P Q) ω ^ 2 ∂μ.toMeasure
        ∃ x ∈ Set.Icc lo hi, ∃ y ∈ Set.Icc lo hi, (x-y)^2 ≤ M * E ∧
          ∀ d, Square μ (fun ω => signal ψ f g m z P ω d - (x/y) * signal ψ f g m z Q ω d)
              (ξ * E) ∧
            Square μ (fun ω => signal ψ f g m z Q ω d - y * signal ψ f g m z U ω d) η := by
  obtain ⟨W,hW⟩ := weights ψ f g
  have hC : 0 ≤ (16:ℝ)^(2*(Δ+ζ)) := by positivity
  filter_upwards [comparison hζ hu hC hM hlo hi W hξ,single hζ hu hC hi W hη]
    with m hm hn
  intro z μ h δ U φ hc hp hpr P Q hP hQ h₁ h₂ E
  obtain ⟨x,hx,y,hy,ha⟩ := hpr P Q hP hQ h₁ h₂
  refine ⟨x,hx,y,hy,?_,fun d => ?_⟩
  · obtain ⟨X,Y,Z,hX,hY,hZ,he,_⟩ := ha 0
    exact he.trans (mul_le_mul_of_nonneg_left (difference μ hX hY) hM)
  let j := Stair.color J Prod.snd d
  let w := Restart.Mask.coefficient m (Tag.menu ψ f) g d
  obtain ⟨X,Y,Z,hX,hY,hZ,he,hR,hS⟩ := ha j
  have hX' := (bounded hX).square μ
  have hY' := (bounded hY).square μ
  have hR' : (remainder X Y (x/y)).square μ := hX'.join hY' _ _
  obtain ⟨hs,hs'⟩ := second hZ μ
  have hS' : (remainder Y Z y).square μ := hY'.join hs _ _
  constructor
  · have hb := hm hc hX' (bounded hY) hx hy he
      (exterior hp hc (hX.1.join hY.1 _ _) hR' hl hR)
    refine entry hc hR' ?_ ((hb.2.2 w (hW m d)).trans
      (mul_le_mul_of_nonneg_left (difference μ hX hY) hξ.le))
    intro ω
    simp only [signal,translated,Sphere.remainder_apply,← hX.2,← hY.2,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold w j
    ring
  · have hb := hn hc (bounded hY) hs (hs'.trans one_le_two) (by rw [abs_of_pos (hlo.trans_le hy.1)]; exact hy.2)
      (exterior hp hc (hY.1.join hZ.1 _ _) hS' hl hS)
    refine entry hc hS' ?_ (hb w (hW m d))
    intro ω
    simp only [signal,translated,Sphere.remainder_apply,← hY.2,← hZ.2,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold w j
    ring

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
