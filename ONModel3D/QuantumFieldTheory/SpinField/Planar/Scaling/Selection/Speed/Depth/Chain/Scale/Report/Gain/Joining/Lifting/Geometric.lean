module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Supported
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual law has simultaneous decay for all prescribed moments.
Only this physical point uses the full spectral gap of the model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice

open Filter Finset MeasureTheory Reference Carrier
open Critical NonGaussian
open Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Observation Outer)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open LocalTest (regular)
open Carrier.Spin.Signal (SeriesBounds Observes symmetricSubspace advance_symmetric series_symmetric)
open scoped Classical Topology

variable {A F : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ}
    {v : Model Q Δ m A} {w : space Q Δ}

open Spectrum (Admitted)
open Carrier.Balance (FixedOn NormLE)
open Carrier.Contact (model_positive)

variable {V : Hilbert v.q} {n a k t r : ℕ} {C D : ℝ}

open Real (exp log)

theorem geometric (v : Model Q Δ m A) (he : Outer v) :
    ∃ a : ℕ, ∃ d > (0:ℝ), ∀ k : ℕ, 2 ≤ k → ∃ C ≥ (0:ℝ),
      ∀ (r : ℕ) (V : Hilbert v.q), Admitted (base v) V → FixedOn (base v).strict r V →
        Zero v V → ∀ D : ℝ, NormLE v.q (4*k) D V → ∀ t : ℕ,
        NormLE v.q k (C*(1+(r:ℝ))^a*exp (-(d*t))*D) (((base v).step^t) V) := by
  obtain ⟨a,R,hR,hR',h⟩ := v.geometric
  refine ⟨a,-log R,neg_pos.mpr (Real.log_neg hR hR'),fun k hk => ?_⟩
  obtain ⟨C,hC,hk'⟩ := h k hk
  refine ⟨C * 2^a,by positivity,?_⟩
  intro r V hv hr hz D hD t
  let X : regular v.fixed := ⟨V,regular_of_fixed hr⟩
  have hx := Zero.remainder (X := X) hz he (admitted_mem hv)
  have hl : Selection.Letter.Packet.Localized (r+1) X := hr r le_rfl
  have hu := hk' t (r+1) X hx hl
  have hs : exp (-(-log R*t)) = R^t := by
    rw [neg_mul,neg_neg,mul_comm,Real.exp_natCast_mul,Real.exp_log hR]
  have hw := (lp_exponent (by omega : k ≤ 4*k) hD).2
  change NormLE v.q k _ (((base v).step^t) X.val)
  rw [stationary_power,hs]
  have hm := Spectrum.power_bound (base v) (by omega : 0 < k)
    (lp_exponent (by omega : k ≤ 4*k) hD) t
  rw [← show X.val = V from rfl,stationary_power] at hm
  refine ⟨hm.1,hu.trans ?_⟩
  rw [Meet.Reading.Orbit.weight,Nat.cast_add,Nat.cast_one]
  have hw' : ((r:ℝ)+1+1)^a ≤ (2*(1+(r:ℝ)))^a :=
    pow_le_pow_left₀ (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) r]) a
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hw' hw lpNorm_nonneg
    (by positivity)) (by positivity : 0 ≤ C*R^t)).trans_eq ?_
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice
end
