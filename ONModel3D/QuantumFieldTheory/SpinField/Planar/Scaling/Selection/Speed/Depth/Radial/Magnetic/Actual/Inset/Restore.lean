module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Center
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restore the original power and return the exact quotient
estimate to the initial field representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Meet (depth)
open Actual.Stream (Ready Ticket dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Residual (shift_scale)
open Meet.Green (discount discount_pos)

theorem prices {I : Type} {g : Filter I} {x : I → ℝ} (hx : PositiveScale g x) (u v : ℕ) :
    ∀ᶠ s in g, x s^(-(u:ℝ)) + x s^(-(v:ℝ)) ≤ x s^(-((max u v+1:ℕ):ℝ)) := by
  have h₀ : -((max u v+1:ℕ):ℝ) < -((max u v:ℕ):ℝ) :=
    neg_lt_neg (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  filter_upwards [absorb hx h₀ 2,hx.pos,hx.zero.eventually_le_const one_pos] with s ht hp hu
  rw [two_mul] at ht
  exact (add_le_add (Real.rpow_le_rpow_of_exponent_ge hp hu
      (neg_le_neg (Nat.cast_le.mpr (le_max_left _ _))))
    (Real.rpow_le_rpow_of_exponent_ge hp hu
      (neg_le_neg (Nat.cast_le.mpr (le_max_right _ _))))).trans ht

omit [Nonempty A] in
theorem restore {p : Letters A} {hh : Homogeneous p}
    {W X : Hilbert p} {C z : ℝ} {R : ℕ} {F : Reverse.Row A R}
    (hk : 1 ≤ k) (hd : 0 < d) (hb : 0 < b) (hz : 0 < z) (hu : z ≤ 1)
    (he : z^(-(u:ℝ)) + z^(-(v:ℝ)) ≤ z^(-((max u v+1:ℕ):ℝ)))

    (hC : 0 ≤ C) (hC' : C ≤ z)
    (hf : Cost p (2*k) f C ((z^n)⁻¹ • F)) (hr : Rep hh k d C d (z^(-(v:ℝ))) X)
    (hw : Shifts hh (2*k) b (z^(-(u:ℝ))) (W-z^n • X)) :
    Cost p (2*k) f (z^(n+1)) F ∧
      Rep hh k d (z^(n+1)) (min b d) (z^(-((max u v+1:ℕ):ℝ))) W := by
  have hp := pow_pos hz n
  have h₀ := Update.Clip.scale_cost (hf.mono hC le_rfl le_rfl hC') (z^n)
  rw [abs_of_pos hp,smul_inv_smul₀ hp.ne',← pow_succ] at h₀
  refine ⟨h₀,?_⟩
  have h₁ := (hr.mono le_rfl le_rfl hC' le_rfl le_rfl).scale (z^n)
  rw [abs_of_pos hp,← pow_succ] at h₁
  obtain ⟨Y,hY,hg⟩ := h₁
  refine ⟨Y,hY,?_⟩
  have h₂ := Shifts.add (lt_min hb hd) hk
    (hw.mono le_rfl (min_le_left _ _) le_rfl)
    (hg.mono le_rfl (min_le_right _ _)
      (mul_le_of_le_one_left (Real.rpow_nonneg hz.le _) (pow_le_one₀ hz.le hu)))
  rw [sub_add_sub_cancel] at h₂
  exact h₂.mono le_rfl le_rfl he

theorem amount {C γ : ℝ} {X : ℕ → ℝ} (hy : PositiveScale l y)
    (hγ : 0 < γ) (hg : γ*B ≤ 1/4) (hC : 0 < C)
    (hx : ∀ᶠ s in l, 0 ≤ X s ∧ X s ≤ y s^2) :
    ∀ᶠ s in slice l y B,
      C*discount γ s.2*(X s.1+y s.1^((3:ℝ)/2)) ∈ Set.Icc (0:ℝ) (y s.1) := by
  have hy' := scale_slice hy B
  have h := Residual.discounted hy hγ hg (show (1:ℝ) < 3/2-1/4 by norm_num)
    (C := 2*C) (by positivity)
  filter_upwards [h,(time_limit l y B).eventually hx,hy'.pos,
    hy'.zero.eventually_le_const one_pos] with s hp hx' hz hu
  have hd := mul_pos hC (discount_pos γ s.2)
  rw [Real.rpow_one] at hp
  refine ⟨mul_nonneg hd.le (add_nonneg hx'.1 (Real.rpow_nonneg hz.le _)),?_⟩
  refine (mul_le_mul_of_nonneg_left
    (add_le_add_left (hx'.2.trans (Residual.two_le hz hu)) _) hd.le).trans ?_
  exact (le_of_eq (by ring)).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset
end
