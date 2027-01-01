module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A centered row controls every test left at the end of the
walk. The terminal residue has radius at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable [Nonempty A] {r M N o : ℕ} {P Q : Letters A} {F : Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Row A N} {C : ℝ} {i : ℕ}

omit [Nonempty A] in
theorem origin {f : Test A n} (hq : ∀ S x, 0 < entries P S x) (hh : Homogeneous P)
    (hk : 0 < k) (hv : v ∈ box 1) (h : τ v (box n) ⊆ box N)
    (hN : 1+n ≤ N) (hf : Input P k t u z T f) (hF : Fine P k a t u C F) :
    |F (place h f)| ≤ C*(1+((1+n:ℕ):ℝ))^a*(z^t*T) := by
  have he := hf.placed hq hh hk (move_inside hv (le_refl (1+n)))
  have hp := hF _ hN (place (move_inside hv (le_refl (1+n))) f) z ⟨hf.positive,hf.small⟩
    T hf.amplitude he.high he.low
  rwa [Translate.lift_place] at hp

omit [Nonempty A] in
theorem initial (hw : Frame l L R S q hκ hc hν η)
    (h : Strong l R (fun s => 2*R s+1) q V) :
    ∃ u : ℕ, ∀ t : ℕ, ∃ k a : ℕ, 2 ≤ k ∧ ∀ B : ℕ, ∀ δ > (0:ℝ),
      ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
        Start (q s) (V s x) k t u B (L s) (R s) (gain δ (L s)) ∧
        ∀ i, Near (2*B+1) (L s) (R s) i → Priced (q s i) k a (gain 1 (L s)) (V s x i) := by
  obtain ⟨u,g⟩ := strip hw (fun _ => Nat.le_succ _) h
  refine ⟨u,fun t => ?_⟩
  obtain ⟨k,a,hk,g⟩ := g t
  refine ⟨k,a,hk,fun B δ hδ => ?_⟩
  have hc := charge (wider B) a (2^a) (by positivity) (half_lt_self hδ)
  filter_upwards [g (2*B) _ (half_pos hδ),g (2*B+1) 1 one_pos,
    hw.top.eventually hc,hw.capacity 0 B] with s gs hs ht hS x hx
  refine ⟨?_,fun i hi => (hs x hx i hi).priced (by omega)⟩
  intro i hi n hn v hv h f z T _ hf
  have h₀ := (Translate.geometry m 0 (spread B (L s)) (le_refl (room (wider B) (L s)))).1
  have h₁ : room (wider B) (L s) ≤ extent m 0 B (L s) := h₀
  have h₂ := room_one (wider B) (L s)
  refine (origin (positive (hw.lower _ _) hκ) (hw.homogeneous _ _)
    (by omega) hv h (by omega) hf (gs x hx i hi)).trans ?_
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (ht n hn)) hf.scale
  rw [mul_comm _ (gain _ _),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n]) a) (gain_pos ..).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
