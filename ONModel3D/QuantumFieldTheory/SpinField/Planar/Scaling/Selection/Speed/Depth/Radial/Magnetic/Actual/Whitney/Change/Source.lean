module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope.Panel
import Mathlib.Tactic.Positivity

/-! Transfer the actual posterior expansion of the original pair of moving laws to every admissible representative and inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change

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

open Chain.Scale.Report.Gain.Carrier.Balance (PosteriorExpansion display Moment)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Update.Clip (order reach)
open Critical.Cut (box_subset)
open Scope (Panel)
open Meet.Taylor (table)

variable {I : Type} {t : Filter I} {σ : I → Time} {s R : I → ℕ}
    {e b : ℝ} {d L J M u : ℕ} {A₀ U : Time → Layers A}

variable (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)

def outer (L m s : ℕ) := L*combine s m

theorem room (hL : 1 ≤ L) (m s : ℕ) : s ≤ outer L m s :=
  (le_combine s m).trans (Nat.le_mul_of_pos_left _ hL)

def base (l : Filter ℕ) (y : ℕ → ℝ) (B : ℝ)
    (hh : ∀ i, Homogeneous (q i)) (V A₀ : Time → Layers A) (J : ℕ) (e b : ℝ) (u : ℕ) :=
  ∀ᶠ i in slice l y B, Decays (q i) (2*J) e (y i.1^3) (A₀ i) ∧
    Shifts (hh i) (2*J) b (y i.1^(-(u:ℝ))) (summed (q i) (V i) - summed (q i) (A₀ i))

include h in
set_option maxHeartbeats 900000 in
theorem source (hr : Overlap.Uniform ν δ) (hB : 0 < B)
    (hd : 2 ≤ d) (hM : 1 ≤ M) :
    ∃ J₀ : ℕ, ∃ L : ℕ, ∃ hL : 1 ≤ L,
      ∀ {J : ℕ}, J₀ ≤ J → ∀ {e b : ℝ} {u : ℕ} {A₀ : Time → Layers A},
        0 < e → 0 < b → base l y B hh V A₀ J e b u →
      ∀ {I : Type} {t : Filter I} {σ : I → Time} {s : I → ℕ},
        Tendsto σ t (slice l y B) → Panel t (fun i => y (σ i).1) s →
      ∀ᶠ i in t, Common.Source hc (positive (hp (σ i)) hκ) (positive (hq (σ i)) hκ)
        (positive (hq (after (σ i))) hκ) (room hL m (s i)) (A₀ (σ i)) d M
        (Real.sqrt (y (σ i).1)) := by
  obtain ⟨_,ε,_,_,_,hε,_,_,_,hpost,_⟩ := hr.resource
  obtain ⟨J₀,J₁,L,hJ₀,hJ₁,hL,H₀⟩ :=
    hpost hc r h.kernel κ hκ d M hd hM
  refine ⟨J₀,L,hL,?_⟩
  intro J hJ e b u A₀ he hb hA I t σ s ht hS
  obtain ⟨d₀,hd₀,C,hC,hg⟩ := h.edges J₀ hJ₀ B hB
  obtain ⟨a,ha⟩ := h.near (2*J₁) (by omega) B hB
  obtain ⟨T,hT,τ,hτ,η,hη,h₀⟩ := H₀ d₀ hd₀ C hC e he b hb u a
  have hy : PositiveScale t (fun i => y (σ i).1) :=
    ⟨ht.eventually (scale_slice h.positive B).pos,(scale_slice h.positive B).zero.comp ht⟩
  have hS' := (hS.combined hy m).multiple hy hL
  filter_upwards [ht.eventually hg,ht.eventually ha,ht.eventually (h.valid B hB),ht.eventually hA,
    hy.pos,hy.zero.eventually_le_const hη,hy.zero.eventually_le_const one_pos,
    hS'.broad T hT,Scope.slow_le hy hS'.slow hτ] with i hg ha hv hA hy' hs' hu hl hr'
  obtain ⟨f,f',g,g',hf,hg,hv₀,_⟩ := hg
  obtain ⟨l',P,O,hP,hO,hpo,_⟩ := hv
  have hZ := hA.2
  rw [hv₀] at hZ
  exact Common.expansion hc _ _ _ hy' (room hL m (s i)) (Nat.le_mul_of_pos_left _ hL)
    (h₀ _ _ _ _ _ _ (hp (σ i)) (hq (σ i)) hf.base.homogeneous (hh (σ i))
      hf.averaged hg.averaged P O hε hP hO hpo _ hy' hs' ha
      (hA.1.mono (Nat.mul_le_mul_left 2 hJ) le_rfl
        (pow_le_of_le_one hy'.le hu (by decide))) (hZ.mono (Nat.mul_le_mul_left 2 hJ)
        le_rfl le_rfl) _ hl hr' _ le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change
end
