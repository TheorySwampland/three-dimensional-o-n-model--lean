module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Decay
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Signal
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Cap

/-! A diverging maximum of the true lattice exterior signal. The primary
law controls each fixed dyadic multiplier along the selected sequence.
At fixed lattice size the neutral cosine bound controls the entire tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Filter QuantumFieldTheory.SpinField Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {s : ℕ → ℕ} {Q : FieldLaw 2}
    {b ρ : ℝ}

theorem window_peak (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hreg : Response.Regular Response.Window.family b betaChi) (hb : 0 ≤ b)
    (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f s Q)
    (hρ : 11/4 < ρ) (hr : ρ < 3) :
    ∃ n, Orbit.Peak (dyadic ν s (fun i => Orbit.window ν hS f (h.pos i))) ((2:ℝ)^ρ) n := by
  obtain ⟨τ,hτ,ht⟩ := exists_between hr
  obtain ⟨c,hc,hl⟩ := Orbit.window_lower hν hS hf hQ h
  obtain ⟨C,_,hC⟩ := Orbit.window_cap hν hS hf
  have hp : 0 < ρ := lt_trans (by norm_num) hρ
  refine peak (Real.one_lt_rpow one_lt_two hp) (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hτ)
    (by positivity) (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hρ) (fun i => hC (h.pos i)) ?_ hc hl
  intro i
  obtain ⟨A,hA⟩ := window_decay hν hS f hreg hb (h.pos i) (hp.trans hτ) ht
  have hs : (1:ℝ) ≤ s i := by exact_mod_cast h.pos i
  refine ⟨A,Eventually.of_forall fun j => ?_⟩
  have he := hA ((2:ℝ)^j*s i) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ one_le_two) hs)
  let X := fun i => Orbit.window ν hS f (h.pos i)
  rw [dyadic_height ν s X τ i j] at he
  exact (le_mul_of_one_le_left
    (mul_nonneg (by positivity) (dyadic_nonneg ν s X i j))
    (Real.one_le_rpow hs (hp.trans hτ).le)).trans he

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
