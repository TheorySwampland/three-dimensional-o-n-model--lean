module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Assemble all measured inputs to the bootstrap at one moving
center. The full panel dominates every negative power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream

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

open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Residual (view atOffset view_after along unitScale unit_power unit_positive
  into_base time_limit)
open Meet.Trajectory (Position)

variable {w : ℕ → ℝ} {P Q : ℕ → ℤ → Letters A} {f g : ℕ → ℤ → Layers A}
    {v : Letters A} {n : ℕ} (h : Linked l w n K v κ D P Q)
    (i : Position l (size D P Q w n))

local notation "a" => size D P Q w n
local notation "z" => unitScale (size D P Q w n)
local notation "left" => view i.val P
local notation "right" => view i.val Q


open Asymptotics
open Real (exp)
open Meet (window)

theorem wide {R : ℕ → ℕ} (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R s:ℝ))
    (hS : ∀ᶠ s in l, exp (2*R s) ≤ 1+(S s:ℝ)) (τ : ℝ) (ht : 0 < τ) :
    ∀ᶠ s in l, y s^(-τ) ≤ (S s:ℝ) := by
  obtain ⟨j,hj⟩ := exists_nat_ge τ
  filter_upwards [Residual.panel hy hr hS j,hy.pos,hy.zero.eventually_le_const one_pos]
    with s he hp hu
  have h₀ : 1 ≤ y s^(-τ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hu (neg_nonpos.mpr ht.le)
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hp hu (neg_le_neg hj)
  rw [Real.rpow_neg hp.le (j:ℝ),Real.rpow_natCast] at h₁
  rw [div_le_iff₀ (by positivity)] at he
  have h₂ : (y s^j)⁻¹ * 4 ≤ 1 + (S s:ℝ) :=
    (inv_mul_le_iff₀ (pow_pos hp j)).mpr he
  linarith only [h₀,h₁,h₂]

def Origin (l : Filter ℕ) (y : ℕ → ℝ)
    (Q : ℕ → ℤ → Letters A) (V : ℕ → ℤ → Layers A) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ),
    ∃ c > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∀ᶠ s in l,
    ∀ j : ℤ, (j.natAbs:ℝ) ≤ B*window y s → ∀ hh : Homogeneous (Q s j),
    Rep hh k c (y s^((1:ℝ)/8)) b (y s^(-(u:ℝ))) (summed (Q s j) (V s j))

include h in
theorem collect {R : ℕ → ℕ}
    (hN : D.sites ⊆ box N) (hs : ∀ s, N ≤ S s)
    (hh : ∀ s j, Homogeneous (Q s j))
    (hκ' : κ ≤ 1) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hK : Respects β K)
    (hv : Along l w fun s j => ValidStep ν hc r κ δ (Q s j) (Q s (j+1)))
    (hf : Offers β K h.lower μ r l w P f) (hg : Offers β K h.lower μ r l w Q g)
    (ht : window z =o[l] fun s => (R s:ℝ)) (hS : ∀ᶠ s in l, exp (2*R s) ≤ 1+(S s:ℝ))
    (ho : Origin l a Q (difference β P Q f g)) :
    Data ν δ hc β r μ h.lower l z
      (p := left) (q := right) (fun s => h.target.floor s.1 (atOffset i.val s)) (fun s => h.source.floor s.1 (atOffset i.val s))
      (fun s => hh s.1 (atOffset i.val s)) (view i.val (difference β P Q f g)) D hN hs := by
  refine ⟨unit_positive h.positive,hκ',hr,hK,?_,edges h hf hg i,near h i,high h i,
    wide (unit_positive h.positive) ht hS,?_,low h i S,precision h i hN hs⟩
  · intro B hB
    filter_upwards [along h.positive h.speed h.length i hB hv] with s hs'
    rw [view_after]
    exact hs'
  intro k hk B hB
  obtain ⟨L,hL,hl⟩ := into_base h.positive i hB
  obtain ⟨c,hc',b,hb,u,ho⟩ := ho k hk L hL
  refine ⟨c,hc',b,hb,64*u,?_⟩
  filter_upwards [hl,(time_limit l z B).eventually (ho.and h.positive.pos)] with s hl hs'
  have hu : z s.1^(-((64*u:ℕ):ℝ)) = a s.1^(-(u:ℝ)) := by
    rw [unitScale,← Real.rpow_mul hs'.2.le]
    congr 1
    push_cast
    ring
  rw [hu,unit_power hs'.2,show ((8:ℕ):ℝ)/64 = 1/8 by norm_num]
  exact hs'.1 _ hl (hh s.1 (atOffset i.val s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
