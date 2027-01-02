module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Normalized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Result
import Mathlib.Tactic.Linarith

/-! A fixed complex Gaussian test of the modular orbit admits preparations on both strict collars. Its exponential price is independent of the interval length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (Stage Heated disk unitRadial disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Geometry.Wedge (Flow Motion Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)

variable {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {m : H →L[ℂ] H}
    {d : ℝ} (F : Stage M D P G.vacuum J C l p)
    (h : Heated M D P C (unitRadial J l p) m)
    (q : Reading (M (disc 1)) G.vacuum J l p)
    (hs : Space G T V) (hSpeed : Speed G T)
    (hd : ∀ r, M (disc r) = disk G r) (hΩ : ‖G.vacuum‖ = 1)

include F h hs hSpeed hd hΩ

theorem uniform (hd' : 0 < d) (he : unitRadial J l p v = exp (-d) • v) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) (z : ℂ) (L : ℝ), 0 ≤ L →
      Both M G.vacuum ((budget n z)⁻¹ • cut (standard q.disk.1 q.disk.2) n z L v) L A := by
  obtain ⟨A,hA,hw⟩ := prepare_backwards F h q hs hSpeed hd hΩ hd' he
  refine ⟨A,hA,fun n z L hL => ?_⟩
  obtain ⟨φ,hφ,hm,hc⟩ := normalized (standard q.disk.1 q.disk.2) n z L v
  rw [hc]
  exact hw L hL φ hφ hm

theorem prepared (hd' : 0 < d) (he : unitRadial J l p v = exp (-d) • v) (n : ℕ) (z : ℂ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ L : ℝ, 0 ≤ L →
      Both M G.vacuum (cut (standard q.disk.1 q.disk.2) n z L v) L A := by
  obtain ⟨A,hA,hw⟩ := uniform F h q hs hSpeed hd hΩ hd' he
  have hb := budget_one n z
  have hp : 0 < budget n z := zero_lt_one.trans_le hb
  refine ⟨A*(budget n z + 1) + budget n z,by nlinarith only [hb,hA],fun L hL => ?_⟩
  have hm : ‖(budget n z:ℂ)‖ ≤ budget n z := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have he' := (hw n z L hL).scale hm
  rwa [Complex.coe_smul,smul_inv_smul₀ hp.ne'] at he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
