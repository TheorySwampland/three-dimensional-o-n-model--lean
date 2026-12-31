module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Support
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Harmonic
import Mathlib.Tactic

/-! Exact inversion in the periodic time coordinate. The positive
time phase acts on the conjugated three-dimensional amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths)
open Mehler (Label)
open Reading (Pair Full)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}

open FixedCenter.Large.Spectrum (wind wind_zero wind_comm coefficient fourier_inversion)

def level (k : Momentum) (i : Fin N) (j : ℤ) (σ : Box L M → Spin N) :=
  conj (reading L M (j,k) i σ) / Real.sqrt M

def surface (k : Momentum) (i : Fin N) (v : Layer N L) : ℂ :=
  (↑(Real.sqrt L.val/(L.val:ℝ)^2) : ℂ) *
    ∑ x, (v x).val i * conj (Fock.translation x k)

theorem half_phase (hL : Even L.val) (r M : ℕ) [NeZero M] (j : ℤ) :
    wind (j : ZMod (M * L.val)) (Affinity.half L r) = Sum.phase r M j := by
  have ht : (↑(Affinity.half L r) : ℂ) = (r:ℂ) * L.val / 2 := by
    rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0),mul_comm]
    exact_mod_cast Affinity.twice hL r
  rw [wind,← Int.cast_natCast (R := ZMod (M * L.val)) (Affinity.half L r),
    ← Int.cast_mul,ZMod.stdAddChar_coe,Sum.phase]
  congr 1
  push_cast
  rw [ht]
  have hn : (L.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr L.pos.ne'
  field_simp

private theorem scaling (L : ℕ+) (M : ℕ) [NeZero M] :
    Real.sqrt L.val/(L.val:ℝ)^2 / (M * L.val : ℕ) =
      1 / (L.val * Real.sqrt (Shape.volume L M)) / Real.sqrt M := by
  have hL : 0 < (L.val:ℝ) := Nat.cast_pos.mpr L.pos
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Shape.volume,Real.sqrt_mul hM.le,show (L.val:ℝ)^3 = (L.val:ℝ)^2 * L.val by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL.le,Nat.cast_mul]
  field_simp
  nlinarith only [Real.sq_sqrt hL.le,Real.sq_sqrt hM.le]

private theorem layer_fourier (k : Momentum) (i : Fin N) (j : ℤ) (σ : Box L M → Spin N) :
    conj (Shape.fourier L M (j,k) (fun x => (σ x).val i)) =
      ∑ t : ZMod (M*L.val), (∑ x, (Periodic.slice t σ x).val i * conj (Fock.translation x k)) *
        conj (wind (j : ZMod (M*L.val)) t) := by
  rw [Shape.fourier_eq,map_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul]
  symm
  refine Fintype.sum_equiv (finTwoArrowEquiv (ZMod L.val)) _ _ fun x => ?_
  change (σ (t,x 0,x 1)).val i * conj (Fock.translation x k) * conj (wind _ t) =
    conj ((σ (t,x 0,x 1)).val i * phase L M (j,k) (t,x 0,x 1))
  rw [Shape.phase_apply,map_mul,map_mul,Complex.conj_ofReal,wind]
  ring

theorem level_eq (k : Momentum) (i : Fin N) (j : ℤ) (σ : Box L M → Spin N) :
    level k i j σ = coefficient (fun t => surface k i (Periodic.slice t σ)) (j : ZMod (M*L.val)) := by
  rw [level,reading,map_div₀,Complex.conj_ofReal,layer_fourier,coefficient]
  simp only [surface,mul_assoc,← Finset.mul_sum]
  have h := congrArg (fun x : ℝ => (x:ℂ)) (scaling L M)
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast] at h
  rw [mul_comm (↑(Real.sqrt L.val/(L.val:ℝ)^2) : ℂ),mul_div_assoc,Complex.ofReal_div,h]
  ring

theorem inverse (k : Momentum) (i : Fin N) (σ : Box L M → Spin N) (t : ZMod (M * L.val)) :
    (∑ j ∈ times L M, wind (j : ZMod (M*L.val)) t * level k i j σ) =
      surface k i (Periodic.slice t σ) := by
  rw [times,Finset.sum_image (show Set.InjOn clock
    (↑(Finset.univ : Finset (ZMod (M*L.val))) : Set (ZMod (M*L.val))) from
      (Function.LeftInverse.injective (g := fun j : ℤ => (j : ZMod (M*L.val))) clock_cast).injOn)]
  simp only [level_eq,clock_cast,mul_comm (wind _ t)]
  exact (fourier_inversion (fun s => surface k i (Periodic.slice s σ)) t).symm

theorem inverse_zero (k : Momentum) (i : Fin N) (σ : Box L M → Spin N) :
    (∑ j ∈ times L M, level k i j σ) = surface k i (Periodic.slice 0 σ) := by
  simpa only [wind_comm _ 0,wind_zero,one_mul] using inverse k i σ 0

theorem inverse_half (hL : Even L.val) (k : Momentum) (i : Fin N) (σ : Box L M → Spin N) :
    (∑ j ∈ times L M, Sum.phase r M j * level k i j σ) =
      surface k i (Periodic.slice (Affinity.half L r) σ) := by
  simpa only [half_phase hL] using inverse k i σ (Affinity.half L r)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
