module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Projects
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Inverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Supply the localized density on the chosen finite sheet, including its exterior moment and the support of each marked potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open Critical Reference Meet Meet.Reading
open Meet.Detection (signal)
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)

variable {A E X : Type} [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S T : Finset Site} (B : Reading.Tests A E)
    (b : Base ℕ X (E →L[ℝ] ℝ)) (r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))

open Word.Survey (Sheet innerSheet LocalDensity Projects)

variable [MeasurableSpace A] {q : Letters A}
    {k N n : ℕ} {cost δ : ℝ} {i : ℤ} {s : ℕ} {x : X}
    {P : ↥(box N) → Sheet N A → Direction}

def exponent (k : ℕ) := k*(k*(2*(k*4)))

def allowance (k N : ℕ) (M : ℝ) :=
  fee k (k*4) * (totalFee (k+1) (2*(k*4)) M +
    densityFee (box N).card k (k*(2*(k*4))) M)

def Applies (n : ℕ) (P : ↥(box N) → Sheet N A → Direction) :=
  ∀ u : ↥(box N), ∀ y z : Sheet N A, (∀ j : ↥(box (4*N)), j.val - u.val ∈ box n → y j = z j) →
    P u y = P u z

local notation "p₀" => entries q (box (4*N))
local notation "W₀" => Shield.density univ P

variable {M : ℝ} {V : Sheet N A → Direction}

set_option maxHeartbeats 850000 in
theorem local_density [MeasurableSingletonClass A]
    (hq : ∀ y, 0 < p₀ y) (hv : ∀ y, constantCoeff (V y) = 1)
    (hp : ∀ u y, constantCoeff (P u y) = 0) (hl : Applies n P)
    (h₀ : 1 ≤ cost) (hM : M ≤ cost) (hK : allowance k N M ≤ cost)
    (hV : ∀ d ≤ k, ∑ y, p₀ y * (1+|coeff d (V y)|)^(2*(k*4)) ≤ M)
    (hP : ∀ u, ∑ y, p₀ y * (1+testNorm k 1 (P u y))^exponent k ≤ M) :
    LocalDensity q k N n cost (outside p₀ (curtain N) V W₀) P := by
  have hW (y) : constantCoeff (W₀ y) = 1 := by
    apply Shield.tilt_unit
    rw [map_sum]
    exact sum_eq_zero fun u _ => hp u y
  refine ⟨⟨fun y _ => (hq y).le,(Meet.Reading.total q _).le,h₀,
    fun u _ y _ => hp u y,?_⟩,?_,hl,outside_one hq hv hW (curtain N),?_⟩
  · intro u _
    have hpow : k*(k*4) ≤ exponent k := by
      unfold exponent
      apply Nat.mul_le_mul_left
      by_cases hk : k = 0
      · simp [hk]
      exact le_trans (by omega : k*4 ≤ 2*(k*4)) (Nat.le_mul_of_pos_left _ (by omega))
    refine le_trans ?_ ((hP u).trans hM)
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg ..)) hpow) (hq y).le
  · intro y z he
    exact outside_same _ _ _ (b := curtain N) (funext fun j => he j.val j.property)
  have ht : (univ : Finset ↥(box N)).Nonempty :=
    ⟨⟨0,Fintype.mem_piFinset.mpr fun _ => mem_Icc.mpr ⟨by simp,by simp⟩⟩,mem_univ _⟩
  have hD := density_price hq ht P k (k*(2*(k*4))) (fun u _ => hp u) (fun u _ => hP u)
  rw [card_univ,Fintype.card_coe] at hD
  have hf : 0 ≤ fee k (k*4) := by unfold fee; positivity
  exact (outside_moment hq hW (curtain N) V k (k*4)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (power_series_price hq V k _ hV) hD) hf).trans hK)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
