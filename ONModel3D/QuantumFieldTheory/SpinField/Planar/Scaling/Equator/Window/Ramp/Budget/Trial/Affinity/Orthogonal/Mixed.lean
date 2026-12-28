module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Definition
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Opposite responses of two sign insertions

After the absolute coupling comparison, the horizontal observable
is increasing in the squared amplitudes. Both the change of
partition and the vertical response are decreasing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal

open MeasureTheory Critical Critical.AxialComparison
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {A B X : Coupling V E}

theorem continuous_sum (p : E → V → ℕ) (ha : Continuous A) (l : V → ℕ) :
    Continuous (fun u => numerator Finset.univ p (A u) l) := by
  unfold numerator boltzmann
  refine continuous_finsetSum _ fun ω _ => Continuous.mul_const ?_ _
  exact (continuous_finsetSum _ fun e _ =>
    ((continuous_apply e).comp ha).mul_const _).rexp

theorem odd (p q : E → V → ℕ) (hA : Ferromagnetic A) (hB : Ferromagnetic B)
    (hX : Dominated A X) (l k : V → ℕ) :
    |pair p q X B l k| * pair p q A B 0 0 ≤ pair p q X B 0 k * pair p q A B l 0 := by
  let P := jointWeight p q A B
  let F (u : V → I) := expectation Finset.univ p (A u) l
  let D (u : V → I) := partition p X u * numerator Finset.univ q (B (otherBlock u)) k
  let μ : Measure (V → I) := Measure.pi fun _ => amplitudePrior
  have hp : BlockPartition P := (hA.block p).combine (hB.block q)
  have hf : Continuous F := (continuous_sum p hA.continuous l).div
    (continuous_partition p hA.continuous) fun u => (partition_positive p A u).ne'
  have hd : Continuous D := (continuous_partition p hX.continuous).mul
    ((continuous_sum q hB.continuous k).comp continuous_otherBlock)
  have hfm : Monotone F := fun _ _ h =>
    sign_expectation_mono p (hA.nonneg _) (hA.mono h) l
  have hgm : Antitone (fun u => D u / P u) := by
    have he (u : V → I) : D u / P u = partition p X u / partition p A u *
        expectation Finset.univ q (B (otherBlock u)) k := div_mul_div_comm .. |>.symm
    intro u v h
    change D v / P v ≤ D u / P u
    rw [he,he]
    exact mul_le_mul ((hX.relative p).ratio (partition_positive p A) h)
      (sign_expectation_mono q (hB.nonneg _) (hB.mono (antitone_otherBlock h)) k)
      (sign_expectation_nonneg q (hB.nonneg _) k)
      (div_pos (partition_positive _ _ _) (partition_positive _ _ _)).le
  have hupper : |pair p q X B l k| ≤ ∫ u, F u * D u ∂μ := by
    unfold pair
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) ((hf.fun_mul hd).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (ae_of_all _ fun u => ?_))
    have hb := numerator_nonneg Finset.univ q (B (otherBlock u))
      (fun e _ => hB.nonneg _ e) k
    have hx := partition_pos Finset.univ p (X u)
    have ha := abs_expectation_le_of_abs_coupling_le Finset.univ p (X u) (A u)
      (fun e _ => hX.absv u e) l
    change |numerator _ _ _ _ * numerator _ _ _ _| ≤
      F u * (partition p X u * numerator _ _ _ _)
    rw [abs_mul,abs_of_nonneg hb,← mul_assoc]
    rw [expectation,abs_div,abs_of_pos hx] at ha
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).mp ha) hb
  have ho := AmplitudeGrid.opposite amplitudePrior hp.continuous hf
    (hd.div hp.continuous fun u => (hp.pos u).ne') (fun u => (hp.pos u).le)
    hp.lattice hfm hgm
  have h₁ (u) : D u / P u * P u = D u := div_mul_cancel₀ _ (hp.pos u).ne'
  have h₂ (u) : F u * (D u / P u) * P u = F u * D u := by rw [mul_assoc,h₁]
  have h₃ (u) : F u * P u = numerator Finset.univ p (A u) l *
      numerator Finset.univ q (B (otherBlock u)) 0 := by
    unfold F P jointWeight expectation partition
    rw [← mul_assoc,div_mul_cancel₀ _ (partition_pos _ _ _).ne']
  simp only [Pi.div_apply,h₂,h₁,h₃] at ho
  have h₀ : 0 ≤ pair p q A B 0 0 := integral_nonneg fun u => (hp.pos u).le
  rw [mul_comm,mul_comm (pair p q X B 0 k)]
  exact (mul_le_mul_of_nonneg_left hupper h₀).trans ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal
