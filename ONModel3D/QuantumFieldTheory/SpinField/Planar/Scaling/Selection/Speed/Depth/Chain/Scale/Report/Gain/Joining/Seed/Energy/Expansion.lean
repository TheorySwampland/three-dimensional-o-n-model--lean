module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.First
import Mathlib.Tactic.Positivity

/-! Sum the angular face estimates, including the bounded initial
range where the truncated discrepancy can always be charged at one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Real (exp)
open Angle (TruncatesAt)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N n t k m R : ℕ} {P : Sensor A 0 L}
    {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {C H d κ δ X : ℝ} {v : Site}

def Prices (ν : ProbabilityMeasure Ω) (κ : ℝ) (k : ℕ) (C H d D : ℝ) :=
  ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N m : ℕ} {P : Sensor A 0 L} {p : Reference.Letters A} {δ : ℝ}
    {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ],
    Reported ν p P κ δ → ∀ {R : ℕ}, 1 ≤ R → m+(R+1) ≤ N →
    Density ν μ L (m+(R+1)+1) (exp (volume (R+1)*C)) →
    TruncatesAt P μ R (m+(R+1)) (H*exp (-(d*(R+1:ℕ)))) →
    ∀ a ∈ box m, lpNorm (term ν P a (R+1) - term ν P a R) k μ ≤ D*exp (-(d/4/k*(R+1:ℕ)))

theorem prices (hν : IsFreeBoundaryState betaChi ν) (hk : 1 ≤ k) (hκ : 0 < κ)
    (hκ' : κ ≤ 1) (C : ℝ) (hH : 0 ≤ H) (hd : 0 < d) :
    ∃ D > (0:ℝ), Prices ν κ k C H d D := by
  obtain ⟨M,hM,hm⟩ := faces hν hk hκ hκ' C hH hd
  refine ⟨24*M,by positivity,?_⟩
  intro A _ _ _ _ L N m P p δ μ _ h R hr hn hw ht a ha
  have hf : Faces P μ k (m+(R+1)) (R+1) (M*exp (-(d/4/k*(R+1:ℕ)))) := hm h.floor hw ht (by omega) (by omega) hn
  rw [mul_assoc]
  exact rung_step h hk hf (by positivity) ha le_rfl

omit [MeasurableSingletonClass A] in
theorem small (P : Sensor A 0 L) (μ : Measure (Word A N × Ω)) [IsProbabilityMeasure μ]
    (n t : ℕ) (h : 1 ≤ X) : TruncatesAt P μ t n X := by
  intro i _ T _
  refine le_trans ?_ h
  refine (integral_mono_of_nonneg (.of_forall fun _ => Reflect.Trial.loss_nonneg _)
    (integrable_const (1:ℝ)) (.of_forall fun _ => Reflect.Trial.loss_one _)).trans ?_
  simp

theorem Prices.small {D : ℝ} (h : Prices ν κ k C (exp 3) 1 D) (hD : 0 < D)
    (hp : Reported ν p P κ δ) (hR : 1 ≤ R) (hr : R ≤ 2) (hn : m+(R+1) ≤ N)
    (hw : Density ν μ L (m+(R+1)+1) (exp (volume (R+1)*C))) (hv : v ∈ box m) :
    lpNorm (term ν P v (R+1) - term ν P v R) k μ ≤ D := by
  have hc : 1 ≤ exp 3 * exp (-(1*((R+1:ℕ):ℝ))) := by
    rw [one_mul,← Real.exp_add,Real.one_le_exp_iff,← sub_eq_add_neg,sub_nonneg]
    exact_mod_cast (show R+1 ≤ 3 by omega)
  refine (h hp hR hn hw (Energy.small _ _ _ _ hc) v hv).trans ?_
  exact mul_le_of_le_one_right hD.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
