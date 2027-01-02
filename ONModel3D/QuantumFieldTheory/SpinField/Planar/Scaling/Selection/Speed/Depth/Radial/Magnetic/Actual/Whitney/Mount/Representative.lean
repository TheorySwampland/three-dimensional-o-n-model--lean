module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Mount.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Initial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Subtract the protected trial from the combined representative before invoking the physical change of law. The difference is small in the same norm as the physical input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney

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

open Actual.Stream (Data Match Ready)
open Actual.Overlap (Setting Trial Uniform)
variable {hhp : ∀ i, Homogeneous (p i)} {P : Time → Layers A}
    {G Gp : ∀ s : Time, Reverse.Row A (S s.1)}
    {Tp : ∀ s : Time, Update.Power.Pair A (S s.1)}

variable (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (f : Trial hc β hκ l y hq hh S H F T j)
    (g : Trial hc β hκ l y hp hhp S P Gp Tp j)

open Chain.Scale.Report.Gain.Carrier (sharpen)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays decays_sub)
open Chain.Scale.Report.Gain.Interior (sharp good)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Actual.Stream (Choice)

variable {J i a u : ℕ} {d b : ℝ} {U : Time → Layers A}

local notation "G₀" => Dual.moved hκ hq p S Gp

def raw (p q : Time → Letters A) (P H U : Time → Layers A) := H+U-layer p q P

omit [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem raw_sum (p q : Time → Letters A) (P H U : Time → Layers A) :
    raw p q P H U + layer p q P = H+U := sub_add_cancel ..

include h g in
set_option maxHeartbeats 1400000 in
theorem representative (hJ : 2 ≤ J) (hn : 4 ≤ n) (hd : 0 < d) (hB : 0 < B)
    (hu : ∀ᶠ s in slice l y B, Choice β (hh s) J n d b u (y s.1)
      ((V+layer p q P) s) (H s) (U s)) :
    ∃ e > (0:ℝ), ∀ᶠ s in slice l y B, Choice β (hh s) J 3 e b u (y s.1)
      (V s) 0 (raw p q P H U s) := by
  obtain ⟨a,ha,_,_,hv⟩ := h.base J (by omega) B hB
  obtain ⟨c,hc',hg⟩ := layer_cost h g (2*J) (by omega) hB
  let w := min a (min c d)
  have hw : 0 < w := lt_min ha (lt_min hc' hd)
  have hw₁ : w ≤ c := (min_le_right ..).trans (min_le_left ..)
  have hw₂ : w ≤ d := (min_le_right ..).trans (min_le_right ..)
  have hy := scale_slice h.positive B
  refine ⟨w,hw,?_⟩
  filter_upwards [hu,hv,hg,layer_symm h g hB,hy.pos,hy.zero.eventually_le_const one_pos,
    absorb_nat hy (by decide : 3 < 4) 3] with s hz hv hp₀ hi hp' he ht
  have h₁ := hz.polynomial.mono le_rfl hw₂ le_rfl
  have h₂ := hz.field.mono le_rfl hw₂ le_rfl
  have h₃ := hp₀.mono le_rfl hw₁ le_rfl
  have h₄ := hv.2.2.mono le_rfl (show w ≤ a from min_le_left ..) le_rfl
  have hx : Decays (q s) (2*J) w (y s.1^3) (raw p q P H U s) := by
    refine (decays_sub (by omega) (Residual.sum_layers (by omega) h₁ h₂) h₃).mono
      le_rfl le_rfl ?_
    linarith only [ht,pow_le_pow_of_le_one hp'.le he hn,
      pow_le_pow_of_le_one hp'.le he (by decide : 4 ≤ 7),
      pow_le_pow_of_le_one hp'.le he (by decide : 4 ≤ 6)]
  have hsymm : Invariant β (raw p q P H U s) := by
    exact fun i a x => congrArg₂ (· - ·) (hz.fixed i a x) (hi i a x)
  have hreal := hz.combined
  rw [Pi.add_apply,Residual.summed_add (by omega) hw h₄ h₃] at hreal
  have hsum : summed (q s) (H s+U s) =
      summed (q s) (raw p q P H U s) + summed (q s) (layer p q P s) := by
    rw [← Residual.summed_add (by omega) hw hx h₃]
    exact congrArg (summed (q s)) (congrFun (raw_sum p q P H U) s).symm
  rw [hsum,add_sub_add_right_eq_sub] at hreal
  have hzero : Decays (q s) (2*J) w (y s.1^7) 0 :=
    (Chain.Scale.Report.Gain.Carrier.Tier.zero_decays (by omega : 1 ≤ 2*J)).mono
      le_rfl le_rfl (by positivity)
  refine ⟨hsymm,hx,hzero,?_,by rwa [zero_add],?_,by rwa [zero_add]⟩
  · rw [zero_add]
    exact hx.mono le_rfl le_rfl (pow_le_of_le_one hp'.le he (by decide : 3 ≠ 0))
  rw [← sub_add_eq_sub_sub,← Residual.summed_add (by omega) hw hzero hx,zero_add]
  exact hreal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney
end
