module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Transport

/-! The interface used by the physical coefficient table. Every
row lives on the unit disk after the prescribed change of chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate conjugate_mono)
open Thermal.Dose.Transport.Physical
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Refined.Blend (Growth)
open Real (exp)
open Set
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {L : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {m : H →L[ℂ] H} {b d e : ℝ}

variable (S : Stage M L P Ω J C l p)
    (h : Heated M L P C (unitRadial J l p) m)
    (q : Reading (M (disc 1)) Ω J l p)

local notation "U" => M (disc 1)

def Bounded {D : VonNeumannAlgebra H} (q : Reading D Ω J l p) (V : Motion H) (F : H → ℝ) (d r : ℝ) : Prop :=
  ∃ w : H, Actual q.disk.1 q.disk.2 (F ∘ V.symm) w ∧ ∀ z : H,
    ‖z‖ ≤ 1 → unitRadial J l p z = exp (-d) • z → ‖⟪w,z⟫_ℂ‖ ≤ r

include S h in
theorem disk (hd : 0 < d) (he : 0 < e) (hb : 0 ≤ b) :
    ∃ K ≥ (1:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ {D A B W : VonNeumannAlgebra H}
      {n : ℕ} {G R : ℝ} (V : Motion H),
      V Ω = Ω → conjugate V W ≤ U → ‖Ω‖ = 1 → join (join D A) B ≤ W →
      Growth W Ω D A B (G*t^(-b)) n → Form.Triple D A B →
      0 ≤ G → chargeAt Ω D (join D A) B ≤ ENNReal.ofReal (R * t^(4*e)) →
      0 ≤ R → Bounded q V (center (Blend.fee D A B Ω) Ω) d (2 * amount G R K d n * t^e) := by
  obtain ⟨K,hK,ha⟩ := primary S h q hd he hb
  refine ⟨K,hK,?_⟩
  intro t ht D A B W n G R V hv hu hΩ hi hg hm hG hr hR
  have hl := (conjugate_mono V hi).trans hu
  rw [conjugate_join,conjugate_join] at hl
  have hh := ha t ht hΩ hl (growth hv hu hg) (triple V hm) hG
    (by rw [← conjugate_join,chargeAt_fixed V hΩ hv]; exact hr) hR
  rwa [move hv hΩ] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
