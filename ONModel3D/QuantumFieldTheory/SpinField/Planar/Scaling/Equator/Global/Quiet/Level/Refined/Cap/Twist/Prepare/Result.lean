module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.State
import Mathlib.Tactic.Linarith

/-! A bounded-mass modular average in either time orientation has a common exponential preparation price on the two open collars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Real (exp)
open Set
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B N : VonNeumannAlgebra H} {Ω x y z : H} {X Y : H →L[ℂ] H}
    {A C R R' ε ε' k K t : ℝ}

open Thermal.Dose.Transport.Physical (disc)
variable {M : Set ℂ → VonNeumannAlgebra H}

open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (Stage Heated disk unitRadial)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Geometry.Wedge (Motion Flow Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular (standard unitary)

variable {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {D : VonNeumannAlgebra H} {P : Set H} {J C₀ : Conjugation H}
    {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {m : H →L[ℂ] H} {d : ℝ}
    (S : Stage M D P G.vacuum J C₀ l p)
    (h : Heated M D P C₀ (unitRadial J l p) m)
    (q : Reading (M (disc 1)) G.vacuum J l p)
    (hs : Space G T V) (hSpeed : Speed G T)
    (hd : ∀ r, M (disc r) = disk G r) (hΩ : ‖G.vacuum‖ = 1)

local notation "U" => unitary (standard (And.left (Reading.disk q)) (And.right (Reading.disk q)))

open MeasureTheory
open UniqueCFT.Modular (motion_continuous)

include S h q hs hSpeed hd hΩ

theorem prepare_integral (hd' : 0 < d) (he : unitRadial J l p z = exp (-d) • z) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ K : ℝ, 0 ≤ K → ∀ φ : ℝ → ℂ, Continuous φ →
      (∫ t in Icc (-K) K, ‖φ t‖) ≤ 1 →
      Both M G.vacuum (∫ t in Icc (-K) K, φ t • U t z) K A := by
  obtain ⟨A,hA,hw⟩ := prepare S h q hs hSpeed hd hΩ hd' he
  refine ⟨2*A,by linarith only [hA],fun K hK φ hφ hm => ?_⟩
  have hc : Continuous (fun t => U t z) := motion_continuous _ _
  exact Both.average hc hφ hm fun t ht =>
    hw K hK t ((abs_le.mpr ht).trans (le_add_of_nonneg_right zero_le_one))

theorem prepare_backwards (hd' : 0 < d) (he : unitRadial J l p z = exp (-d) • z) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ K : ℝ, 0 ≤ K → ∀ φ : ℝ → ℂ, Continuous φ →
      (∫ t in Icc (-K) K, ‖φ t‖) ≤ 1 →
      Both M G.vacuum (∫ t in Icc (-K) K, φ t • U (-t) z) K A := by
  obtain ⟨A,hA,hw⟩ := prepare S h q hs hSpeed hd hΩ hd' he
  refine ⟨2*A,by linarith only [hA],fun K hK φ hφ hm => ?_⟩
  have hc : Continuous (fun t : ℝ => U (-t) z) :=
    (motion_continuous _ _).comp continuous_neg
  exact Both.average hc hφ hm fun t ht =>
    hw K hK (-t) ((abs_neg t).trans_le
      ((abs_le.mpr ht).trans (le_add_of_nonneg_right zero_le_one)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
