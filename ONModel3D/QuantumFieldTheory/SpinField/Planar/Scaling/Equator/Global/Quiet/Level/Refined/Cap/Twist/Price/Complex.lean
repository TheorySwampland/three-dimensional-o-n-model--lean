module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Uniform
import Mathlib.Tactic.Linarith

/-! A bound for the complex coefficient on the physical disk.
Both quadratures are tested at the same cutoff with a common fee. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Refined.Blend (Growth fee)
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

include S h in
theorem complex_bound (hd : 0 < d) (he : 0 < e) (hb : 0 ≤ b) :
    ∃ K ≥ (1:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ {D A B : VonNeumannAlgebra H}
      {w z : H} {n : ℕ} {G R : ℝ},
      ‖Ω‖ = 1 → join (join D A) B ≤ U → Growth U Ω D A B (G*t^(-b)) n →
      Form.Triple D A B → 0 ≤ G → chargeAt Ω D (join D A) B ≤ ENNReal.ofReal (R * t^(4*e)) →
      0 ≤ R → Actual q.disk.1 q.disk.2 (fee D A B Ω) w →
      ‖z‖ ≤ 1 → unitRadial J l p z = exp (-d) • z →
      ‖⟪w,z⟫_ℂ‖ ≤ 2 * amount G R K d n * t^e := by
  obtain ⟨N,_,hu⟩ := uniform hd he hb
  obtain ⟨K,hK,hf⟩ := Filtered.uniform S h q N
  refine ⟨K,hK,?_⟩
  intro t ht D A B w z n G R hΩ hi hg hm hG hr hR hw hz h₀
  obtain ⟨ha,hb'⟩ := hf d hd z hz h₀
  have h₁ := hu t ht hΩ hi hg hm hG hr hR hw.reads (zero_le_one.trans hK) ha
  have h₂ := hu t ht hΩ hi hg hm hG hr hR hw.reads (zero_le_one.trans hK) hb'
  have hj := Filtered.quarter_fixed q hw.in_range
  rw [Filtered.real_inner hj z,Complex.ofReal_re] at h₁
  rw [Filtered.imag_inner hj z,Complex.ofReal_re] at h₂
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
