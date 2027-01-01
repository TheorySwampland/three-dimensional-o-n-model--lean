module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Sum
import Mathlib.Tactic.Positivity

/-! Pay the interpolation loss after dividing by the retained power, in the dual norm and in the translation quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick

open Finset Filter Reference
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Residual (Rep)
open Actual.Reverse (Cost)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : I → Letters A} {hh : ∀ i, Homogeneous (q i)} {S : I → ℕ}
    {l : Filter I} {y : I → ℝ}
    {V W : ∀ i, Hilbert (q i)} {G H : ∀ i, Reverse.Row A (S i)}
    {k n d : ℕ}

def Accurate (l : Filter I) (y : I → ℝ) (hh : ∀ i, Homogeneous (q i))
    (S : I → ℕ) (n : ℕ) (V : ∀ i, Hilbert (q i)) (G : ∀ i, Reverse.Row A (S i)) : Prop :=
  (∃ j ≥ (2:ℕ), ∃ a : ℕ, ∀ᶠ i in l, Cost (q i) j a (y i^n) (G i)) ∧
  ∀ k ≥ (2:ℕ), ∃ e > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∀ᶠ i in l,
    Rep (hh i) k e (y i^n) b (y i^(-(u:ℝ))) (V i)

theorem lower {C : ℝ} (hy : PositiveScale l y) (h : d+k < n) :
    ∀ᶠ i in l, |(y i^d)⁻¹| * (C*y i^n) ≤ y i^k := by
  filter_upwards [hy.pos,Residual.absorb_nat hy h C] with i hi hp
  rw [abs_of_pos (inv_pos.mpr (pow_pos hi _)),inv_mul_le_iff₀ (pow_pos hi d),← pow_add]
  exact hp

theorem Price.divide (h : Price l y hh S n V G) (hy : PositiveScale l y) (hk : d+k < n) :
    Accurate l y hh S k (fun i => (y i^d)⁻¹ • V i) (fun i => (y i^d)⁻¹ • G i) := by
  constructor
  · obtain ⟨j,hj,a,C,hC,hg⟩ := h.1
    refine ⟨j,hj,a,?_⟩
    filter_upwards [hg,lower (C := C) hy hk,hy.pos] with i hg hc hi
    exact (Update.Clip.scale_cost hg _).mono (by positivity) le_rfl le_rfl hc
  intro t ht
  obtain ⟨e,he,b,hb,u,C,_,hv⟩ := h.2 t ht
  refine ⟨e,he,b,hb,d+u,?_⟩
  filter_upwards [hv,lower (C := C) hy hk,hy.pos] with i hv hc hi
  exact (hv.scale _).mono le_rfl le_rfl hc le_rfl (Residual.cancel hi d u).le

theorem Accurate.congr (h : Accurate l y hh S n V G) (hv : ∀ᶠ i in l, V i = W i)
    (hg : ∀ᶠ i in l, G i = H i) : Accurate l y hh S n W H := by
  constructor
  · obtain ⟨j,hj,a,h₁⟩ := h.1
    refine ⟨j,hj,a,?_⟩
    filter_upwards [hg,h₁] with i hi h₁
    rwa [← hi]
  intro k hk
  obtain ⟨e,he,b,hb,u,h₁⟩ := h.2 k hk
  refine ⟨e,he,b,hb,u,?_⟩
  filter_upwards [hv,h₁] with i hi h₁
  rwa [← hi]

theorem Accurate.node {c : ℝ} (h : Accurate l (fun i => c*y i) hh S n V G)
    (hy : PositiveScale l y) (hc : 1 ≤ c) : Price l y hh S n V G := by
  have hc' := zero_lt_one.trans_le hc
  constructor
  · obtain ⟨j,hj,a,h₁⟩ := h.1
    refine ⟨j,hj,a,c^n,by positivity,?_⟩
    filter_upwards [h₁] with i hi
    rwa [mul_pow] at hi
  intro k hk
  obtain ⟨e,he,b,hb,u,h₁⟩ := h.2 k hk
  refine ⟨e,he,b,hb,u,c^n,by positivity,?_⟩
  filter_upwards [h₁,hy.pos] with i hi hp
  rw [mul_pow] at hi
  exact hi.mono le_rfl le_rfl le_rfl le_rfl
    (Real.rpow_le_rpow_of_nonpos hp (le_mul_of_one_le_left hp.le hc)
      (neg_nonpos.mpr (Nat.cast_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick
end
