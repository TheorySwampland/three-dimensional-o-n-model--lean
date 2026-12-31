module

public import ONModel3D.StatisticalMechanics.Cylinder.Linear.Complex
import Mathlib.Tactic

/-! Restrict a test to a plane and then sum the translates of that test
against the character in the normal direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation
open FixedCenter.Large.Spectrum (step wind wind_zero)
open Concentration (Axis)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
  {d : Fin 3} {n : ℕ} [NeZero n] (A : Axis (step p) d n)
  {u : Spin N → ℝ} {g : T → ℂ}

def plane (u : Spin N → ℝ) (g : T → ℂ) (σ : T → Spin N) :=
  ∑ x, if A.coord x = 0 then (u (σ x) : ℂ) * g x else 0

omit [NeZero n] in
theorem restrict_plane (u : Spin N → ℝ) (hg : ∀ x a, g (x - A.lift a) = g x)
    (a : ZMod n) (σ : T → Spin N) :
    sample A (plane A u g) a σ =
      ∑ x, if A.coord x = a then (u (σ x) : ℂ) * g x else 0 := by
  unfold sample plane
  rw [← Equiv.sum_comp (Equiv.subRight (A.lift a))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.subRight_apply, map_sub, A.right, sub_eq_zero, torusShift,
    add_sub_cancel, hg]

theorem plane_wave (u : Spin N → ℝ) (hg : ∀ x a, g (x - A.lift a) = g x)
    (k : ZMod n) (σ : T → Spin N) :
    wave A (plane A u g) k σ =
      Complex.normSq (∑ x, (u (σ x) : ℂ) * (wind k (A.coord x) * g x)) := by
  unfold wave harmonic
  simp only [restrict_plane A u hg, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine congrArg Complex.normSq (Finset.sum_congr rfl fun x _ => ?_)
  rw [Finset.sum_eq_single (A.coord x)]
  · rw [ite_eq_left rfl]
    ring
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), zero_mul]
  · exact fun hx => (hx (Finset.mem_univ _)).elim

theorem remove_axis {β : ℝ} (hn : Even n) (hβ : 0 ≤ β) (e : Fin N) (h : ℝ)
    (hu : Continuous u) (hg : ∀ x a, g (x - A.lift a) = g x) (k : ZMod n) :
    (∫ σ, Complex.normSq (∑ x, (u (σ x) : ℂ) * (wind k (A.coord x) * g x))
      ∂(fieldLaw β p e h).toMeasure) ≤
    ∫ σ, Complex.normSq (∑ x, (u (σ x) : ℂ) * g x) ∂(fieldLaw β p e h).toMeasure := by
  have hc : Continuous (plane A u g) := by
    refine continuous_finsetSum _ fun x _ => ?_
    split_ifs
    · exact (Complex.continuous_ofReal.comp (hu.comp (continuous_apply x))).mul_const _
    · exact continuous_const
  have hd : DependsOn (plane A u g) {x | A.coord x = 0} := by
    intro σ τ hs
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [hs x hx]
    · rfl
  simpa only [plane_wave A u hg, wind_zero, one_mul] using wave_le_zero A hn hβ e h hc hd k

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear
end
