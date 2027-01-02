module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Blend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Differentiate on one finite set of directions. The interpolation weights cancel the common drifting background exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase

set_option maxHeartbeats 1400000

section

open Finset
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Form extract weight weight_power)
open Perturb.Pick (evaluate extract_total)
open Adjacent (Curve step_pos extract_const_smul)
open scoped Classical

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {P : ℕ → X → F}

def node (n : ℕ) (i : Fin (n+1)) := Adjacent.step n * i.val

def weights (n : ℕ) (i : Fin (n+1)) (_s : ℕ) :=
  (Adjacent.step n)⁻¹ * Actual.Update.Power.weight n 1 i.val

theorem sum_weights (n s : ℕ) : ∑ i, weights n i s = 0 := by
  have ht : ∑ i ∈ range (n+1), Actual.Update.Power.weight n 1 i = 0 := by
    simpa only [pow_zero,mul_one,ite_eq_right (by decide : (0:ℕ) ≠ 1)] using
      Actual.Update.Power.weight_power (Nat.zero_le n) 1
  rw [← Fin.sum_univ_eq_sum_range] at ht
  simp only [weights,← mul_sum,ht,mul_zero]

theorem slope (hP : ∀ i < n, Form (i+1) (P i)) (x ξ : X) (s : ℕ) (t : ℝ) :
    (∑ i, weights n i s • evaluate P (x + node n i • ξ) n t) =
      evaluate (Adjacent.direction P ξ) x n t := by
  have h := (Adjacent.affine x ξ).evaluate hP (show n*1 ≤ n by simp) t
  have he := h.first (step_pos n).ne'
  rw [← Fin.sum_univ_eq_sum_range,smul_sum] at he
  simp only [smul_smul] at he
  rw [show (∑ i, weights n i s • evaluate P (x + node n i • ξ) n t) = _
    from he.symm]
  simp only [evaluate,extract_total,extract_const_smul]
  refine sum_congr rfl fun i _ => ?_
  have hf := hP i.val i.isLt
  have hw := (Curve.line hf x ξ i.isLt).derivative.unique
    (Curve.line hf x ξ le_rfl).derivative
  rw [hw]
  rfl

end

section

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Filter Finset Reference MeasureTheory NonGaussian
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance sharpen)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects Route zeroMean zeroMean_decays
  zeroMean_sum zeroMean_mean sharpen_decays decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule NormLE slim_layers)
open Actual.Update (Layers Invariant)
open Actual.Update.Ring (Step input input_le input_two)
open Actual.Residual (slice after Rep scale_slice time_limit next_slice absorb_nat)
open Actual.Overlap (Setting)
open Actual.Stream (fieldError)
open Actual.Physical (Centered)
open Exact (Local Paired Normal Evolves)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ s, Lower (p s) κ} {hq : ∀ s, Lower (q s) κ}
    {hh : ∀ i, Homogeneous (q i)} {hhp : ∀ i, Homogeneous (p i)}
    {H V P U T : Time → Layers A} {k n j : ℕ} {B : ℝ}

open Adjacent (Error Bounded blend blend_sum blend_local)
variable {Y W : Fin (n+1) → Time → Layers A}
local notation "y₀" => (fun s : Time => y (Prod.fst s))

section

def Trace (l : Filter ℕ) (y : ℕ → ℝ) (hh : ∀ i, Homogeneous (q i))
    (j : ℕ) (H U : Time → Layers A) : Prop :=
  ∀ B > (0:ℝ), Error (slice l y B) (fun s => y s.1) hh j
    (fun s => summed (q s) (H s) - summed (q s) (U s))

omit [Nonempty A] in
theorem Trace.move (hy : PositiveScale l y) (hκ : 0 < κ)
    (hp : ∀ s, Lower (p s) κ) (hq : ∀ s, Lower (q s) κ)
    (hne : Near l y p q) (hH : Local l y p 6 H) (hU : Local l y p 6 U)
    (hx : Trace l y hhp (j+4) H U) (hh : ∀ i, Homogeneous (q i)) :
    Trace l y hh j (moved p q H) (moved p q U) := by
  intro B hB
  have he := (hx B hB).congr (hH.summed hU hB |>.mono fun _ h => h.symm)
  have hu := hH.difference hU hy
  have ht := Change.error hh (scale_slice hy B)
    (fun s => positive (hp s) hκ) (fun s => positive (hq s) hκ)
    (fun k hk => hne k hk B hB) (fun k hk => room hu hy hk hB) he
  obtain ⟨a,ha,h₁⟩ := room hH hy le_rfl hB
  obtain ⟨b,hb,h₂⟩ := room hU hy le_rfl hB
  refine ht.congr ?_
  filter_upwards [h₁,h₂] with s h₁ h₂
  rw [Pi.sub_apply,Change.sharpen_sub]
  exact Overlap.summed_difference (lt_min ha hb)
    (sharpen_decays (positive (hp s) hκ) (positive (hq s) hκ) (by decide)
      (h₁.mono le_rfl (min_le_left ..) le_rfl))
    (sharpen_decays (positive (hp s) hκ) (positive (hq s) hκ) (by decide)
      (h₂.mono le_rfl (min_le_right ..) le_rfl))

omit [Nonempty A] in
theorem Trace.fixed (hH : Local l y q 6 H) (hx : Trace l y hh (j+1) H U)
    (hy : PositiveScale l y) (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ) :
    Paired l y hh j (Rebase.fixed hκ hq H) U := by
  intro k hk B hB
  obtain ⟨e,he,b,hb,u,hx⟩ := (hx B hB).estimate (scale_slice hy B) (Nat.lt_succ_self j) k hk
  obtain ⟨a,ha,hH⟩ := hH 2 le_rfl B hB
  refine ⟨e,he,b,hb,u,?_⟩
  filter_upwards [hx,hH] with s hx hH
  obtain ⟨G,hG,hg⟩ := hx
  obtain ⟨c,hc⟩ := Change.adjust_constant (positive (hq s) hκ) ha hH
  have hv := Chain.Scale.Report.Gain.Carrier.Tier.constant_shifts
    (d := b) (hh s) (by omega : 1 ≤ 2*k) c
  rw [← hc] at hv
  have hw := Residual.shift_sub (by omega) hb hg hv
  rw [add_zero] at hw
  refine ⟨G,hG,?_⟩
  convert hw using 1
  unfold Rebase.fixed
  abel

end

section

omit [Nonempty A] in
theorem shift_sum (hy : PositiveScale l y) (hB : 0 < B)
    (hV : ∃ e > (0:ℝ), ∃ C, ∀ᶠ s in slice l y B, Decays (q s) 2 e C (V s))
    (hY : Local l y q 6 H) :
    ∀ᶠ s in slice l y B, summed (q s) ((V+H) s) =
      summed (q s) (V s) + summed (q s) (H s) := by
  obtain ⟨e,he,C,hv⟩ := hV
  obtain ⟨d,hd,h⟩ := room hY hy le_rfl hB
  filter_upwards [hv,h] with s hv h
  exact Residual.summed_add (k := 1) le_rfl (lt_min he hd)
    (hv.mono le_rfl (min_le_left ..) le_rfl) (h.mono le_rfl (min_le_right ..) le_rfl)

omit [Nonempty A] in
theorem blend_match (hy : PositiveScale l y)
    (hV : ∀ B > (0:ℝ), ∃ e > (0:ℝ), ∃ C, ∀ᶠ s in slice l y B, Decays (q s) 2 e C (V s))
    (hY : ∀ i, Local l y q 6 (Y i)) (hW : ∀ i, Local l y q 7 (W i))
    (hm : ∀ i, Paired l y hh j (V+Y i) (W i)) :
    Trace l y hh j (blend (weights n) Y) (blend (weights n) W) := by
  intro B hB
  have hs (i : Fin (n+1)) : Error (slice l y B) y₀ hh j
      (fun s => summed (q s) ((V+Y i) s) - summed (q s) (W i s)) :=
    Error.make (fun k hk => hm i k hk B hB)
  have ht := scale_slice hy B
  have hw := Error.sum (T := univ) (X := fun i s =>
      weights n i s.1 • (summed (q s) ((V+Y i) s) - summed (q s) (W i s)))
    ht (fun i _ => (hs i).scale ht (Bounded.const _ (weights n i 0)))
  refine hw.congr ?_
  filter_upwards [blend_sum hY hB (weights n),blend_sum hW hB (weights n),
    eventually_all.mpr fun i => shift_sum hy hB (hV B hB) (hY i)] with s h₁ h₂ hs
  rw [h₁,h₂]
  simp only [hs,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib]
  rw [← sum_smul,sum_weights,zero_smul,zero_add]

omit [Nonempty A] [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem moved_blend (p q : Time → Letters A) (Y : Fin (n+1) → Time → Layers A) :
    moved p q (blend (weights n) Y) = blend (weights n) (fun i => moved p q (Y i)) := by
  funext s
  change Change.cut (p s) (q s) (∑ i, weights n i s.1 • Y i s) =
    ∑ i, weights n i s.1 • (Change.cut (p s) (q s)) (Y i s)
  simp only [map_sum,map_smul]

omit [Nonempty A] in
theorem pair_difference (hy : PositiveScale l y) (hκ : 0 < κ)
    (hp : ∀ s, Lower (p s) κ) (hq : ∀ s, Lower (q s) κ) (hne : Near l y p q)
    (hV : ∀ B > (0:ℝ), ∃ e > (0:ℝ), ∃ C, ∀ᶠ s in slice l y B, Decays (q s) 2 e C (V s))
    (hY : ∀ i, Local l y p 7 (Y i)) (hW : ∀ i, Local l y q 7 (W i))
    (hU : Local l y p 7 U)
    (h₁ : Trace l y hhp (j+1+4) (blend (weights n) Y) U)
    (h₂ : Trace l y hh (j+1) (blend (weights n) W) T)
    (hm : ∀ i, Paired l y hh (j+1) (V+moved p q (Y i)) (W i)) :
    Paired l y hh j (fixed hκ hq (moved p q U)) T := by
  have hu := h₁.move hy hκ hp hq hne (blend_local (a := weights n) hy
    (fun i => Bounded.const _ (weights n i 0)) hY) (hU.lower hy (by decide)) hh
  rw [moved_blend] at hu
  have hv := blend_match hy hV (fun i => moved_local hκ hp hq hy (hY i)) hW hm
  refine Trace.fixed (moved_local hκ hp hq hy hU) ?_ hy hκ hq
  intro B hB
  have h := scale_slice hy B
  exact (((hv B hB).sub (hu B hB) h).add (h₂ B hB) h).congr
    (.of_forall fun s => by abel)

end

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase
end
