module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Band.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Turn
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity

/-! One fixed ordinary-information budget controls every translated
and dilated pair of concentric disks with the same radius ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}

open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_inv conjugate_commutant mem_conjugate)
open UniqueCFT.Entropy.Sweep (PlanarRigid magnify)
open scoped Pointwise

variable {C ρ : ℝ} {U : Motion H}

theorem Budget.move (h : Budget Q Ω Q.commutant P C)
    (hv : U Ω = Ω) (hi : conjugate U Q = R) (hp : conjugate U P = B) :
    Budget R Ω R.commutant B C := by
  intro a ha Y hy hn hx
  let X := U.conjStarAlgEquiv.symm Y
  have hm : X ∈ Q.commutant := mem_conjugate.mp (by
    rw [← conjugate_commutant,hi]
    exact hy)
  have hw : U (X Ω) = Y Ω := by
    change U (U.symm (Y (U Ω))) = _
    rw [hv,U.apply_symm_apply]
  have hr : ‖X‖ ≤ Real.exp a := Relocate.bounded U.symm Y (Real.exp_pos _).le hn
  have hu : ‖X Ω‖ = 1 := by rw [← U.norm_map (X Ω),hw,hx]
  rw [← hw,← hi,conjugate_commutant,← hp,mutualInfo_conjugate U hu]
  exact h a ha X hm hr hu

theorem Budget.translate (h : Budget (M (ball 0 s)) Ω (M (ball 0 s)).commutant
    (M (ball 0 r)) C) (hr : PlanarRigid Ω M) (c : ℂ) :
    Budget (M (ball c s)) Ω (M (ball c s)).commutant (M (ball c r)) C := by
  obtain ⟨V,hV,hg⟩ := Rim.translate hr (-c)
  have he (a : ℝ) : conjugate V (M (ball 0 a)) = M (ball c a) := by
    rw [← hg _ isOpen_ball isBounded_ball]
    congr 1
    ext z
    simp [dist_eq_norm,sub_eq_add_neg]
  exact h.move hV (he _) (he _)

local notation "W" => planeNet G.net

theorem Budget.scale (h : Budget (W (ball 0 1)) G.vacuum (W (ball 0 1)).commutant
    (W (ball 0 ρ)) C) (hd : Cell.Dilates G) (hs : 0 < s) :
    Budget (W (ball 0 s)) G.vacuum (W (ball 0 s)).commutant (W (ball 0 (s*ρ))) C := by
  obtain ⟨U,hU,hg⟩ := Table.conjugates hs (hd _ hs)
  have he (a : ℝ) : conjugate U⁻¹ (W (ball 0 a)) = W (ball 0 (s*a)) := by
    rw [hg _ isOpen_ball isBounded_ball,conjugate_inv]
    change W (s • ball 0 a) = _
    rw [smul_ball hs.ne',smul_zero,Real.norm_of_nonneg hs.le]
  exact h.move (U := U⁻¹) (U.symm_apply_eq.mpr hU.symm) (by simpa only [mul_one] using he 1) (he _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band
end
