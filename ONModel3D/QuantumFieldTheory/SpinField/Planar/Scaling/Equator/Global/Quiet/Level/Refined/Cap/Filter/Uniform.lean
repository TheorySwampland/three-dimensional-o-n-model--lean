module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Reality

/-! A single choice of constant works on the unit ball of every
positive energy level. The cutoff and the two quadratures use
one physical disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate)
open Thermal.Dose.Transport.Physical
open Real (exp log)
open Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω x y z : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K m : H →L[ℂ] H} {r d : ℝ}

open Thermal.Dose.Transport.Physical.Quarter (Reading)

variable (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m)
    (q : Reading (M (disc 1)) Ω J l p)

local instance uniformReal : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

include S h in
theorem uniform (N : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ d > 0, ∀ z : H, ‖z‖ ≤ 1 → unitRadial J l p z = exp (-d) • z →
      Price q.disk.1 q.disk.2 (real J z) d N A ∧
      Price q.disk.1 q.disk.2 (imag J z) d N A := by
  let L := Selection.Threshold.band ((unitRadial J l p).restrictScalars ℝ) (N:ℝ)
  let _ : FiniteDimensional ℝ L := band_dim h _
  obtain ⟨A,hA,hg⟩ := lift q.disk.1 q.disk.2 L
  refine ⟨A,hA,fun d hd z hz he => ?_⟩
  have hr (w : H) (hw : ‖w‖ ≤ 1) (hf : J.act w = w)
      (hv : unitRadial J l p w = exp (-d) • w) :
      Price q.disk.1 q.disk.2 w d N A := by
    obtain ⟨X,h₁,h₂,h₃⟩ := hg w hw ((q.flip w).symm.trans hf)
    obtain ⟨hc,hb⟩ := priced S h q hd hv X h₃
    exact price S q hv X hc hb h₁ h₂
  exact ⟨hr _ ((real_le J z).trans hz) (fixed J z) (real_mode S.heats he),
    hr _ ((imag_le J z).trans hz) (fixed J _) (imag_mode S.heats he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
