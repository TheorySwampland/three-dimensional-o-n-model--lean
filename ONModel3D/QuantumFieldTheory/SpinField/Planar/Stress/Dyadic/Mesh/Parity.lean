module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the two symmetry estimates after moving the marked cell

The inversion-odd first moment carries one spatial length. The even
sector uses only the sum of the initial wall predictions. The smaller
of the two strict gains works at every sufficiently distant mirror.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology
open Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ}
  {W : Site → Observable} {H : ℝ}

theorem RootMoments.first_box (h : RootMoments ν r W H) (i : Fin 3) :
    InBox ν r (Root.first r W i) :=
  InBox.sum (fun u hu => (h.readings u hu).smul _)

theorem RootMoments.first_invariant (h : RootMoments ν r W H) (i : Fin 3) :
    Invariant (Root.first r W i) := by
  intro O σ τ he
  simp only [Root.first, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun u hu => congrArg ((u i : ℝ) • ·) (h.invariant u hu O σ τ he)

private theorem weaken_gain {R d ε e C K : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    (hε : ε ≤ e) (hC : 0 ≤ C) (hK : C ≤ K) :
    C * R ^ (d + e) ≤ K * R ^ (d + ε) :=
  mul_le_mul hK (Real.rpow_le_rpow_of_exponent_ge hR hR' (add_le_add_right hε _))
    (by positivity) (hC.trans hK)

theorem momentDecay_of_gains {a b C D : ℝ} (ho : OddGain ν a C) (he : EvenGain ν b D)
    (hC : 0 < C) (hD : 0 < D) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ r : ℕ in atTop, ∀ W H, RootMoments ν r W H →
      MomentDecay ν r W k (min a b) (max C D * H) := by
  obtain ⟨m, hm⟩ := ho
  obtain ⟨n, hn⟩ := he
  let k := max 1 (max m n)
  have hk : 1 ≤ k := le_max_left _ _
  refine ⟨k, hk, ?_⟩
  filter_upwards [hm, hn, eventually_gt_atTop 0] with r hodd heven hr W H h s hs
  have hrs := (Nat.le_mul_of_pos_left r hk).trans hs
  have hs' := hr.trans_le hrs
  have hmo := (Nat.mul_le_mul_right r (show m ≤ k from
    (le_max_left _ _).trans (le_max_right _ _))).trans hs
  have hne := (Nat.mul_le_mul_right r (show n ≤ k from
    (le_max_right _ _).trans (le_max_right _ _))).trans hs
  have ht : 0 < (r : ℝ) / s := by positivity
  have ht' : (r : ℝ) / s ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hrs)
  have hc : 0 < max C D := hC.trans_le (le_max_left _ _)
  constructor
  · have hu := weaken_gain (d := 2) ht ht' (min_le_left a b) hC.le (le_max_left C D)
    have hv (i : Fin 3) := (hodd _ (h.first_box i) (h.first_invariant i) (h.odd i)
      (h.sixth i) s hmo).trans (mul_le_mul_of_nonneg_right hu ENNReal.toReal_nonneg)
    refine (Finset.sum_le_sum fun i _ => hv i).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h.odd_bound (by positivity)).trans_eq (by ring)
  · have hu := weaken_gain (d := 1) ht ht' (min_le_right a b) hD.le (le_max_right C D)
    have hv (u : Site) (hu' : u ∈ box r) :=
      (heven _ (h.readings u hu') (h.invariant u hu') (h.centered u hu') s hne).trans
        (mul_le_mul_of_nonneg_right hu (prediction_nonneg _ _))
    refine (Finset.sum_le_sum hv).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h.even_bound (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
