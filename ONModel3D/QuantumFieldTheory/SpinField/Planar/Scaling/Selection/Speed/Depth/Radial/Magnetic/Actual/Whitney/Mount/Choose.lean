module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Mount.Start
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the new representative in the fixed symmetric subspace. The signed row fixes the comparison class independently of the moment order. -/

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

include h f g in
set_option maxHeartbeats 1000000 in
theorem choose (e : Match l y hh S (V+layer p q P) H G₀ F n k)
    (hn : 4 ≤ n) (J : ℕ) (hJ : 2 ≤ J) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∃ U : Time → Layers A,
    ∀ᶠ s in slice l y B, Choice β (hh s) J n d b u (y s.1)
      ((V+layer p q P) s) (H s) (U s) := by
  obtain ⟨d,hd,b,hb,u,he⟩ := (e.2 B hB).2 J hJ
  obtain ⟨_,_,hs'⟩ := f.small
  obtain ⟨c,hc',hg⟩ := (hs' B hB).field (2*J) (by omega)
  obtain ⟨a,ha,_,_,hv⟩ := base h g J hJ hB
  let Q (s : Time) := Choice β (hh s) J n (min c d) b u (y s.1)
    ((V+layer p q P) s) (H s)
  refine ⟨min c d,lt_min hc' hd,b,hb,u,fun s => Classical.epsilon (Q s),?_⟩
  have hy := scale_slice h.positive B
  filter_upwards [he,hg,hv,f.symmetric B hB,hy.pos,hy.zero.eventually_le_const one_pos,
    absorb_nat hy (show 1 < 4 by decide) 2] with s he hg hv hi hp' hu ht
  obtain ⟨h₁,h₂,h₃⟩ := hv
  have hq' := positive (hq s) hκ
  have hh' : Decays (q s) (2*J) c (y s.1^7) (H s) := hg
  obtain ⟨U,hU,hs',hz⟩ := he.project h₁ h.respects hq' (by omega) hd hb (by
    rw [map_sub,Residual.fixed hq' (by omega) ha h₁ h.respects h₃ h₂,
      Residual.fixed hq' (by omega) hc' h₁ h.respects hh' hi])
  have h₄ := hU.mono le_rfl (min_le_right c d) le_rfl
  have h₅ := hh'.mono le_rfl (min_le_left c d) le_rfl
  refine Classical.epsilon_spec (p := Q s) ⟨U,hs',h₄,h₅,?_,Residual.invariant_sum hi hs',hz,?_⟩
  · rw [two_mul,pow_one] at ht
    exact (Residual.sum_layers (by omega) h₅ h₄).mono le_rfl le_rfl
      ((add_le_add (pow_le_pow_of_le_one hp'.le hu (by decide : 4 ≤ 7))
        (pow_le_pow_of_le_one hp'.le hu hn)).trans ht)
  rw [Residual.summed_add (by omega) (lt_min hc' hd) h₅ h₄,sub_add_eq_sub_sub]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney
end
