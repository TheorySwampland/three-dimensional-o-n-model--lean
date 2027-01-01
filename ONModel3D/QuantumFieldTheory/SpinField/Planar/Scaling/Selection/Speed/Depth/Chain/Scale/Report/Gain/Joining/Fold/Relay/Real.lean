module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Rated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! At degree zero, test the real row directly on its own free reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P : Panel (↥V → A)} {l : ℕ} {H K H' K' δ : ℝ} {f : P.I → Direction}

def discrete {Ω I : Type} [Fintype I] (T : Kernel Ω I) (g : I → ℝ) (x : Ω) :=
  ∑ i, T.prob x i * g i

omit [Fintype κ] in
theorem discrete_pair (S : System (↥V → A) κ) (P : Panel (↥V → A))
    (O : (↥V → A) → Direction) (f : P.I → Direction) :
    coeff 0 (S.law.law (O * report P.kernel f)) =
      S.law.mass ((fun x => coeff 0 (O x)) * discrete P.kernel (fun i => coeff 0 (f i))) := by
  simp only [Model.law,Model.mass,Model.base,report,discrete,Pi.mul_apply,
    coeff_zero_eq_constantCoeff_apply,map_sum,map_mul,constantCoeff_C]

theorem Rated.zero (hk : 0 ≤ K) (hg : Guard d.k d.r P.regionᶜ O H)
    (ha : ∀ g, |S.law.mass ((fun x => coeff 0 (O x)) * discrete P.kernel g)| ≤
      K*P.charge.absMean g) :
    Rated S d P O 0 K H := by
  refine ⟨Nat.zero_le _,hk,hg,?_⟩
  intro f _ _ _
  rw [zero_test,discrete_pair]
  exact (ha _).trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (P.charge.mean_mono fun i => test_constant d.k d.r (f i)) hk)
    (mul_nonneg hg.nonneg d.positive))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
