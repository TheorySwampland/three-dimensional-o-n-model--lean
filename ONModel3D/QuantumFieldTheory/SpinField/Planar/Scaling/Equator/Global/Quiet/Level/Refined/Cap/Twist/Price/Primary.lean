module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Complex
import Mathlib.Tactic.Linarith

/-! One centered actual representative on the physical unit disk.
The bound is uniform in the relative thickness and in the unit
ball of the energy eigenspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Refined.Blend (Growth)
open Real (exp)
open Set
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {L : VonNeumannAlgebra H} {P : Set H} {Ω z : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {m : H →L[ℂ] H} {b d e : ℝ}

variable (S : Stage M L P Ω J C l p)
    (h : Heated M L P C (unitRadial J l p) m)
    (q : Reading (M (disc 1)) Ω J l p)

local notation "U" => M (disc 1)
attribute [local instance] InnerProductSpace.complexToReal

include S h q in
theorem orthogonal (hd : 0 < d) (he : unitRadial J l p z = exp (-d) • z) :
    ⟪Ω,z⟫_ℂ = 0 := by
  have hΩ : unitRadial J l p Ω = exp (-0) • Ω := by
    rw [neg_zero,Real.exp_zero,one_smul]
    exact Filtered.vacuum S q ⟨unit_mem.1,unit_mem.2.le⟩
  have hi : unitRadial J l p (Complex.I • z) = exp (-d) • Complex.I • z := by
    rw [map_smul,he,smul_comm]
  have hr := Filtered.orthogonal h hΩ he hd.ne
  have hh := Filtered.orthogonal h hΩ hi hd.ne
  rw [real_inner_eq_re_inner ℂ] at hr hh
  rw [inner_smul_right] at hh
  change (Complex.I * ⟪Ω,z⟫_ℂ).re = 0 at hh
  rw [Complex.I_mul_re,neg_eq_zero] at hh
  exact Complex.ext hr hh

variable [TopologicalSpace.SeparableSpace H]

include S h in
theorem primary (hd : 0 < d) (he : 0 < e) (hb : 0 ≤ b) :
    ∃ K ≥ (1:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ {D A B : VonNeumannAlgebra H}
      {n : ℕ} {G R : ℝ},
      ‖Ω‖ = 1 → join (join D A) B ≤ U → Growth U Ω D A B (G*t^(-b)) n →
      Form.Triple D A B → 0 ≤ G → chargeAt Ω D (join D A) B ≤ ENNReal.ofReal (R * t^(4*e)) →
      0 ≤ R → ∃ w : H, Actual q.disk.1 q.disk.2 (center (Blend.fee D A B Ω) Ω) w ∧
      ∀ z : H, ‖z‖ ≤ 1 → unitRadial J l p z = exp (-d) • z →
        ‖⟪w,z⟫_ℂ‖ ≤ 2 * amount G R K d n * t^e := by
  obtain ⟨K,hK,hb'⟩ := complex_bound S h q hd he hb
  refine ⟨K,hK,?_⟩
  intro t ht D A B n G R hΩ hi hg hm hG hr hR
  obtain ⟨w,_,hw⟩ := actual q.disk.1 q.disk.2 hΩ hg
    (mul_nonneg hG (Real.rpow_nonneg ht.1.le _)) hm hi
  refine ⟨_,hw.centered,fun z hz hv => ?_⟩
  rw [center_inner (orthogonal S h q hd hv)]
  exact hb' t ht hΩ hi hg hm hG hr hR hw hz hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
