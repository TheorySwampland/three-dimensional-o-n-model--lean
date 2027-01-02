module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Mount.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Start the simultaneous comparison with room in the field and dual estimates, before raising the requested accuracy. -/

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

local notation "W" => V+layer p q P

include h f g in
theorem initial :
    ∃ k, Match l y hh S W H G₀ F 4 k := by
  obtain ⟨k,hk,hg⟩ := Dual.small h g
  obtain ⟨i,_,hf⟩ := f.small
  refine ⟨max k i,hk.trans (le_max_left ..),fun B hB => ?_⟩
  have hy := scale_slice h.positive B
  have he := absorb_nat hy (by decide : 4 < 6) 3
  constructor
  · obtain ⟨a,ha⟩ := hg B hB
    obtain ⟨b,hb⟩ := Stream.small_row h.positive hf hB
    refine ⟨max a b,?_⟩
    filter_upwards [ha,hb,he,hy.pos,hy.zero.eventually_le_const one_pos] with s h₁ h₂ ht hp hu
    refine (Stream.subtract (h₁.mono (by positivity) (le_max_left ..) (le_max_left ..) le_rfl)
      (h₂.mono (by positivity) (le_max_right ..) (le_max_right ..) le_rfl)).mono
      (by positivity) le_rfl le_rfl ?_
    linarith only [ht,pow_le_pow_of_le_one hp.le hu (by decide : 6 ≤ 7),
      pow_nonneg hp.le 6]
  intro J hJ
  obtain ⟨d,hd,b,hb,u,hv⟩ := h.initial J hJ B hB
  obtain ⟨c,hc,hc'⟩ := layer_cost h g (2*J) (by omega) hB
  obtain ⟨e,he',hf'⟩ := (hf B hB).field (2*J) (by omega)
  obtain ⟨d',hd',_,_,ha⟩ := h.base J (by omega) B hB
  let w := min d (min c (min e d'))
  have hw : 0 < w := lt_min hd (lt_min hc (lt_min he' hd'))
  have hw₁ : w ≤ c := (min_le_right ..).trans (min_le_left ..)
  have hw₂ : w ≤ e := ((min_le_right ..).trans (min_le_right ..)).trans (min_le_left ..)
  have hw₃ : w ≤ d' := ((min_le_right ..).trans (min_le_right ..)).trans (min_le_right ..)
  refine ⟨w,hw,b,hb,u,?_⟩
  filter_upwards [hv,hc',hf',ha,he,hy.pos,hy.zero.eventually_le_const one_pos]
    with s h₀ h₁ h₂ h₃ ht hp hu
  have hz := h₁.mono le_rfl hw₁ le_rfl
  rw [Pi.add_apply,Residual.summed_add (by omega) hw (h₃.2.2.mono le_rfl hw₃ le_rfl) hz]
  obtain ⟨R,hR,hr⟩ := h₀
  have hr' : Rep (hh s) J w (y s.1^8+y s.1^6) b (y s.1^(-(u:ℝ)))
      (summed (q s) (V s) + summed (q s) (layer p q P s)) := by
    have hR' := hR.mono le_rfl (show w ≤ d from min_le_left ..) le_rfl
    refine ⟨R+layer p q P s,Residual.sum_layers (by omega) hR' hz,?_⟩
    rw [Residual.summed_add (by omega) hw hR' hz,add_sub_add_right_eq_sub]
    exact hr
  have hH : Decays (q s) (2*J) w (y s.1^7) (H s) := h₂.mono le_rfl hw₂ le_rfl
  refine (hr'.sub (by omega) hw hH).mono le_rfl le_rfl ?_ le_rfl le_rfl
  linarith only [ht,pow_le_pow_of_le_one hp.le hu (by decide : 6 ≤ 7),
    pow_le_pow_of_le_one hp.le hu (by decide : 6 ≤ 8)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney
end
