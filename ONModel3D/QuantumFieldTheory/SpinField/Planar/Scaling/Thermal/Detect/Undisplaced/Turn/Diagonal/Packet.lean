module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Diagonal.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Diagonal.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row

/-! Fourth moments of packets on two adjacent layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone.Diagonal

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Cone
open Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

section

variable {β : ℝ}

open MeasureTheory Filter
open scoped Topology ComplexConjugate

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {N : Normal} {F G : Observable} {w : Site}

variable {D E : Observable}

theorem row_integrable (hν : Row β ν)
    (hF : Side ν N F) (hG : Side ν N G) (n : ℕ) :
    Integrable (fun σ => F σ * G (σ ∘ N.mirror (-(n:ℤ)))) ν.toMeasure :=
  hF.toLocal.mem.integrable_mul
    (hG.toLocal.mem.comp_measurePreserving (N.mirror_preserving hν.reflected _))

theorem row_left (hν : Row β ν) (hF : Side ν N F)
    (hG : Side ν N G) (hD : Side ν N D) (hE : Side ν N E) (n : ℕ) :
    row ν N ((2:ℝ) • F - G - D) E n =
      2 * row ν N F E n - row ν N G E n - row ν N D E n := by
  have h₁ := (row_integrable hν hF hE n).const_mul 2
  have h₂ := row_integrable hν hG hE n
  have h₃ := row_integrable hν hD hE n
  simp only [row, Transfer.reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
  refine (integral_sub (h₁.sub h₂) h₃).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub h₁ h₂, integral_const_mul]

theorem row_right (hν : Row β ν) (hE : Side ν N E)
    (hF : Side ν N F) (hG : Side ν N G) (hD : Side ν N D) (n : ℕ) :
    row ν N E ((2:ℝ) • F - G - D) n =
      2 * row ν N E F n - row ν N E G n - row ν N E D n := by
  have h₁ := (row_integrable hν hE hF n).const_mul 2
  have h₂ := row_integrable hν hE hG n
  have h₃ := row_integrable hν hE hD n
  simp only [row, Transfer.reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    mul_left_comm (E _) 2]
  refine (integral_sub (h₁.sub h₂) h₃).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub h₁ h₂, integral_const_mul]

theorem Side.motion (hF : Side ν N F) (hν : Row β ν)
    (hw : N.ht w = 0) (j : ℤ) : Side ν N (Diagonal.move (j • w) F) :=
  (Side.move hF) hν (by rw [map_zsmul, hw, smul_zero])

theorem Side.stencil (hF : Side ν N F) (hν : Row β ν)
    (hw : N.ht w = 0) (j : ℤ) : Side ν N (stencil w F j) :=
  ((((Side.motion hF) hν hw j).smul 2).sub ((Side.motion hF) hν hw _)).sub ((Side.motion hF) hν hw _)

theorem row_stencil (hν : Row β ν)
    (hF : Side ν N F) (hG : Side ν N G) (hw : N.ht w = 0) (n : ℕ) (a b : ℤ) :
    row ν N (stencil w F b) (stencil w G a) n =
      difference (trace ν N.v w (Diagonal.flip N G) F n) (b-a) := by
  have hs := row_left hν ((Side.motion hF) hν hw b) ((Side.motion hF) hν hw (b+1))
    ((Side.motion hF) hν hw (b-1)) ((Side.stencil hG) hν hw a) n
  refine hs.trans ?_
  have h (j : ℤ) := row_right hν ((Side.motion hF) hν hw j) ((Side.motion hG) hν hw a)
    ((Side.motion hG) hν hw (a+1)) ((Side.motion hG) hν hw (a-1)) n
  simp only [stencil,h,row_translate hν hw,difference]
  rw [show b - (a+1) = b-a-1 by omega, show b - (a-1) = b-a+1 by omega,
    show b+1-a = b-a+1 by omega, show b+1-(a+1) = b-a by omega,
    show b+1-(a-1) = b-a+2 by omega, show b-1-a = b-a-1 by omega,
    show b-1-(a+1) = b-a-2 by omega, show b-1-(a-1) = b-a by omega]
  ring

end

section

variable {β : ℝ}

open MeasureTheory Filter
open scoped Topology ComplexConjugate

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {N : Normal} {F G : Observable} {w : Site}
open Finset

theorem Side.packet (hf : Side ν N F) (hν : Row β ν)
    (hw : N.ht w = 0) (m : ℕ) (c : ℕ → ℝ) : Side ν N (packet m c w F) :=
  Side.sum _ fun i => ((Side.stencil hf) hν hw i).smul _

theorem row_packet (hν : Row β ν)
    (hF : Side ν N F) (hG : Side ν N G) (hw : N.ht w = 0)
    (n m : ℕ) (c d : ℕ → ℝ) :
    row ν N (packet m c w F) (packet m d w G) n =
      packetSum m c d (difference (trace ν N.v w (Diagonal.flip N G) F n)) := by
  unfold packetSum
  let r := fun σ : SpinConfiguration 2 => σ ∘ N.mirror (-(n:ℤ))
  let H := fun (i j : ℕ) σ =>
    c j * d i * (stencil w F j σ * stencil w G i (r σ))
  have hi (i j : ℕ) : Integrable (H i j) ν.toMeasure :=
    (row_integrable hν ((Side.stencil hF) hν hw _) ((Side.stencil hG) hν hw _) n).const_mul _
  have he (σ : SpinConfiguration 2) :
      packet m c w F σ * packet m d w G (r σ) =
        ∑ i ∈ range m, ∑ j ∈ range m, H i j σ := by
    simp only [packet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold H
    ring
  change (∫ σ, packet m c w F σ * packet m d w G (r σ) ∂ν.toMeasure) = _
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold H
  rw [integral_const_mul, ← row_stencil hν hF hG hw]
  rfl

private theorem four {A B C D : Observable}
    (hν : Row β ν)
    (hA : Side ν N A) (hB : Side ν N B) (hC : Side ν N C) (hD : Side ν N D) :
    ∃ φ : C(UnitInterval,ℂ) →L[ℂ] ℂ,
      ‖φ‖ ≤ (row ν N A A 0 + row ν N B B 0) + (row ν N C C 0 + row ν N D D 0) ∧
      ∀ n : ℕ, φ (monomial n) =
        (row ν N A C n : ℂ) + row ν N B D n +
          Complex.I * ((row ν N B C n : ℂ) - row ν N A D n) := by

  obtain ⟨U,hU,hu⟩ := row_moments hν hA hC
  obtain ⟨V,hV,hv⟩ := row_moments hν hB hD
  obtain ⟨W,hW,hw⟩ := row_moments hν hB hC
  obtain ⟨Z,hZ,hz⟩ := row_moments hν hA hD
  refine ⟨U + V + Complex.I • (W-Z), ?_, fun n => ?_⟩
  · refine (norm_add_le (U+V) (Complex.I • (W-Z))).trans ?_
    refine (add_le_add (norm_add_le U V) (ContinuousLinearMap.opNorm_smul_le Complex.I (W-Z))).trans ?_
    rw [Complex.norm_I, one_mul]
    exact (add_le_add (add_le_add hU hV) ((norm_sub_le W Z).trans (add_le_add hW hZ))).trans_eq
      (by ring)
  · simp only [_root_.add_apply, _root_.smul_apply,
      _root_.sub_apply, smul_eq_mul, hu, hv, hw, hz]

/-- The four real pairings give one complex functional, uniformly bounded
in the transverse frequency and the length of the finite packet. -/
theorem packet_moments (hν : Row β ν)
    (hF : Side ν N F) (hG : Side ν N G) (hw : N.ht w = 0)
    (hf : Summable (difference (trace ν N.v w (Diagonal.flip N F) F 0)))
    (hg : Summable (difference (trace ν N.v w (Diagonal.flip N G) G 0)))
    (m : ℕ) (p : ℝ) :
    ∃ φ : C(UnitInterval,ℂ) →L[ℂ] ℂ,
      ‖φ‖ ≤ (∑' i, |difference (trace ν N.v w (Diagonal.flip N F) F 0) i|) +
        (∑' i, |difference (trace ν N.v w (Diagonal.flip N G) G 0) i|) ∧
      ∀ n : ℕ, φ (monomial n) =
        let f := difference (trace ν N.v w (Diagonal.flip N G) F n)
        (m:ℝ)⁻¹ • ((packetSum m (realPart p) (realPart p) f : ℂ) +
          packetSum m (imagPart p) (imagPart p) f +
          Complex.I * (packetSum m (imagPart p) (realPart p) f -
            packetSum m (realPart p) (imagPart p) f)) := by
  obtain ⟨U,hU,hu⟩ := four hν ((Side.packet hF) hν hw m (realPart p)) ((Side.packet hF) hν hw m (imagPart p))
    ((Side.packet hG) hν hw m (realPart p)) ((Side.packet hG) hν hw m (imagPart p))
  simp only [row_packet hν hF hF hw, row_packet hν hG hG hw] at hU
  simp only [row_packet hν hF hG hw] at hu
  refine ⟨(m:ℝ)⁻¹ • U, ?_, fun n => ?_⟩
  · have h := hU.trans (add_le_add (packet_le m p hf) (packet_le m p hg))
    rw [← mul_add] at h
    refine (ContinuousLinearMap.opNorm_smul_le (m:ℝ)⁻¹ U).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hm : m = 0
    · subst m
      rw [Nat.cast_zero, inv_zero, zero_mul]
      exact add_nonneg (tsum_nonneg fun _ => abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
      (inv_mul_cancel_left₀ (by exact_mod_cast hm) _)
  · rw [_root_.smul_apply, hu]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone.Diagonal
end
