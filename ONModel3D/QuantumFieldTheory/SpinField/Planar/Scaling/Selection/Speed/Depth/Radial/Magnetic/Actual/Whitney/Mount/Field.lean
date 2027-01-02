module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Representative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Read the moving trial potential on the common likelihood window at each radius. The true relative potential remains in its original equivalence class. -/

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

def layer (p q : Time → Letters A) (P : Time → Layers A) (s : Time) :=
  sharpen (p s) (q s) (P s)

include h g in
theorem layer_cost (J : ℕ) (hJ : 2 ≤ J) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∀ᶠ s in slice l y B, Decays (q s) J d (y s.1^6) (layer p q P s) := by
  obtain ⟨_,_,hs'⟩ := g.small
  obtain ⟨d,hd,hP⟩ := (hs' B hB).field J hJ
  refine ⟨d,hd,?_⟩
  filter_upwards [hP,absorb_nat (scale_slice h.positive B) (by decide : 6 < 7) 2] with s he hv
  exact (sharpen_decays (positive (hp s) hκ) (positive (hq s) hκ) (by omega)
    (show Decays (p s) J d (y s.1^7) (P s) from he)).mono le_rfl le_rfl hv

include h g in
theorem layer_symm (hB : 0 < B) :
    ∀ᶠ s in slice l y B, Invariant β (layer p q P s) := by
  obtain ⟨_,_,_,_,he⟩ := h.edges 1 le_rfl B hB
  filter_upwards [he,g.symmetric B hB] with s hs' hi
  obtain ⟨_,_,_,_,h₁,h₂,_⟩ := hs'
  intro i a x
  simp only [layer,sharpen,sharp,Chain.Scale.Report.Gain.Interior.good,h₁.base.symmetric.mass,h₂.base.symmetric.mass,hi i a x]
  rfl

include h g in
theorem base (J : ℕ) (hJ : 2 ≤ J) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in slice l y B,
      Symmetric β (q s) ∧ Invariant β ((V+layer p q P) s) ∧
        Decays (q s) (2*J) d C ((V+layer p q P) s) := by
  obtain ⟨d,hd,C,hC,hv⟩ := h.base J (by omega) B hB
  obtain ⟨c,hc,h'⟩ := layer_cost h g (2*J) (by omega) hB
  have hy := scale_slice h.positive B
  refine ⟨min c d,lt_min hc hd,C+1,by positivity,?_⟩
  filter_upwards [hv,h',layer_symm h g hB,hy.pos,hy.zero.eventually_le_const one_pos]
    with s h₀ h₁ h₂ hp hu
  exact ⟨h₀.1,Residual.invariant_sum h₀.2.1 h₂,Residual.sum_layers (by omega)
    (h₀.2.2.mono le_rfl (min_le_right ..) le_rfl)
    (h₁.mono le_rfl (min_le_left ..) (pow_le_one₀ hp.le hu))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney
end
