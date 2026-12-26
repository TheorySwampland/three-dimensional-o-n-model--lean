module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair.Estimate
import Mathlib.Tactic

/-! At any mesh observation, resampling loses at most a constant
times the square root of the single-edge rejection bound per side.
The right limit includes zero rejection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair

open MeasureTheory Finset
open Four.Stream
open Leaf (Side)
open scoped ENNReal

open Filter Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C K R τ a : ℝ} {t : E → ℝ}

theorem bound (h : Resample.Valid G t m Δ C R) (hd : Fill.Degree G)
    (hr : ∀ e, Radial.Control G t m Δ e) (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    (hp : ∀ e, (∫ x, Resample.reject G t Δ C K R e x ∂Tilted.law G t m Δ) ≤ τ)
    (j : Fin m) (hT : ∀ᵐ z ∂Resample.joint G t m Δ C K R, ∀ i : Side E,
      Damage.radius G (Polar.time Δ j) i (now (Reload.out G z) (j.val+1)) ∈ Set.Icc (1/2:ℝ) 2) :
    Tilted.gain G t ≤ (∫ ω, G.gain t (Polar.time Δ j) (now ω (j.val+1)) ∂Resample.law G t m Δ C K R) +
      constant N G.β * Damage.scale C (Polar.time Δ j) * Real.sqrt τ * Fintype.card (Side E) := by
  let L := ∫ ω, reading G t Δ j ω ∂Resample.law G t m Δ C K R
  let S := Damage.scale C (Polar.time Δ j)
  let f (a : ℝ) := L + constant N G.β * S * a * Fintype.card (Side E)
  have hf : Continuous f := by unfold f; fun_prop
  change Tilted.gain G t ≤ f (Real.sqrt τ)
  refine ge_of_tendsto ((hf.tendsto (Real.sqrt τ)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (Real.sqrt τ)))) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hs : Real.sqrt τ < a := ha
  have ha₀ := (Real.sqrt_nonneg _).trans_lt hs
  have hn : (Fintype.card E : ℝ) ≤ Fintype.card (Side E) := by
    simp only [Side, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
  have hc := (h.count_le hp).trans
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp hs.le).2 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hn (sq_nonneg a)))
  have he := (scaled h hd hr hm j hT ha₀.le).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 24))) (scale_nonneg _ _))
  unfold f
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ ha₀
  refine he.trans_eq ?_
  unfold constant S
  ring

theorem bound_law (h : Resample.Valid G t m Δ C R) (hd : Fill.Degree G)
    (hr : ∀ e, Radial.Control G t m Δ e) (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    (hp : ∀ e, (∫ x, Resample.reject G t Δ C K R e x ∂Tilted.law G t m Δ) ≤ τ)
    (j : Fin m) (hT : ∀ᵐ ω ∂Resample.law G t m Δ C K R, ∀ i : Side E,
      Damage.radius G (Polar.time Δ j) i (now ω (j.val+1)) ∈ Set.Icc (1/2:ℝ) 2) :
    Tilted.gain G t ≤ (∫ ω, G.gain t (Polar.time Δ j) (now ω (j.val+1)) ∂Resample.law G t m Δ C K R) +
      constant N G.β * Damage.scale C (Polar.time Δ j) * Real.sqrt τ * Fintype.card (Side E) :=
  bound h hd hr hm hp j ((Resample.Valid.out G t m Δ C K R).quasiMeasurePreserving.ae hT)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair
end
