module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Read
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Gaussian

/-! A finite family of scalar spin readings. The squared norm of
the complete signal is constant on the spin space. This persists
under independent concatenation, even at repeated sites. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open scoped Topology ComplexConjugate ENNReal
variable {I K L : Type} [Fintype K] [Fintype L]

structure Channel (I K : Type) [Fintype K] where
  atSite : K → I
  color : K → Fin 2
  amp : K → ℝ
  energy : ℝ
  square : ∀ σ, ∑ k, (amp k * coord (color k) (atSite k) σ)^2 = energy

namespace Channel

def paired (x : K → I) (b : K → ℝ) : Channel I (K × Fin 2) where
  atSite j := x j.1
  color := Prod.snd
  amp j := b j.1
  energy := ∑ j, b j ^ 2
  square := by
    intro σ
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coord,mul_pow,← Finset.mul_sum]
    have hs : (∑ c : Fin 2, (σ (x j)).val c ^ 2) = ‖(σ (x j)).val‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [Real.inner_apply, sq]
      rfl
    rw [hs, norm_eq_of_mem_sphere, one_pow, mul_one]

variable (A : Channel I K)

def scale (t : ℝ) : Channel I K where
  atSite := A.atSite
  color := A.color
  amp k := t * A.amp k
  energy := t^2 * A.energy
  square := by
    intro σ
    simp only [mul_assoc,mul_pow,← Finset.mul_sum]
    simpa only [mul_pow] using congrArg (t^2 * ·) (A.square σ)

def join (B : Channel I L) : Channel I (K ⊕ L) where
  atSite := Sum.elim A.atSite B.atSite
  color := Sum.elim A.color B.color
  amp := Sum.elim A.amp B.amp
  energy := A.energy + B.energy
  square := by
    intro σ
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (A.square σ) (B.square σ)

def signal (σ : I → Spin 2) (k : K) := A.amp k * coord (A.color k) (A.atSite k) σ

def radial (q : I → ℝ) (σ : I → Spin 2) (k : K) :=
  Real.sqrt (q (A.atSite k)) * A.signal σ k

theorem signal_cont : Continuous A.signal := by
  unfold signal coord
  fun_prop

theorem radial_cont : Continuous (fun p : (I → ℝ) × (I → Spin 2) => A.radial p.1 p.2) := by
  unfold radial signal coord
  fun_prop

theorem radial_one (σ : I → Spin 2) : A.radial 1 σ = A.signal σ := by
  funext k
  simp [radial]

theorem radial_le {q : I → ℝ} (hq : 0 ≤ q) (ht : q ≤ 1) (σ : I → Spin 2) :
    ∑ k, A.radial q σ k ^ 2 ≤ A.energy := by
  rw [← A.square σ]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [radial, mul_pow, Real.sq_sqrt (hq _)]
  exact mul_le_of_le_one_left (sq_nonneg _) (ht _)

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
