module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Boundary
import Mathlib.Tactic.Positivity

/-! Pass the field error estimate to every shifted comparison and
absorb the boundary cost by an arbitrary power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement

open Filter Finset Reference Asymptotics
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Residual (slice slot after Inside Budget)
open Jet (Fields Laws Series Solvers)
open Word.Arm (Sampling)
open Update.Power (Pair)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m N n : ℕ} {K : Channel (width m) A}
    {κ r : ℝ} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {β : Group3 →* Equiv.Perm A} {g l : Filter ℕ} {y : ℕ → ℝ}
    {R S j : ℕ → ℕ} {p q : Time → Letters A} {Z : ℕ → ℕ → Letters A}
    {D : Detector A X} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hz : ∀ s i, Lower (Z s i) κ} {hh : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {w : Solvers Z S X}
    {Y : Fields X Z} {F : Laws A X S} {x : ℕ → X}
    {hq : ∀ s, Lower (q s) κ} {hq' : ∀ s, Homogeneous (q s)}

variable (h : Point l g y R j p q Z D x)
    (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)

local notation "H" => field hκ hz Y R j y x n
local notation "G" => row F R j y x n
local notation "U" => force hc hκ hz Y F R j y x n
local notation "S₁" => S ∘ j


open Chain.Scale.Report.Gain.Carrier (advance)
open Real (exp)

theorem move_bound {p q p' q' : Letters A}
    (a : Homogeneous p) (a' : Homogeneous p')
    (b : ∀ V x, 0 < entries p V x) (b' : ∀ V x, 0 < entries p' V x)
    (he : p = p') (hf : q = q') (ht : K.push p = q)
    (L M T : Update.Layers A) (k : ℕ) {d C : ℝ}
    (hv : ∀ hu : K.push p' = q', Source.Bound q' k d C (Polynomial.residual a' b' hu L M T)) :
    Source.Bound q k d C (summed q M - advance a b ht (summed p L) - summed q T) := by
  subst p' q'
  rw [← sub_add_eq_sub_sub]
  exact hv ht

include h z in
theorem forward [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] (hq : ∀ s, Lower (q s) κ) (hq' : ∀ s, Homogeneous (q s))
    (hn : 0 < n) (k : ℕ) (hk : 2 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      Source.Bound (q (after s)) k d (y s.1^n)
        (Stream.fieldError hq' hκ hq H s ht - summed (q (after s)) (U s).1) := by
  obtain ⟨d,hd,c,hc',C,hC,he⟩ := Polynomial.Series.error z n hn k hk
  have hp := Residual.time_limit l y B
  have hy := Residual.subsidy h.scale h.room hc' (n+1)
  have ht := Residual.absorb_nat h.scale (Nat.lt_succ_self n) C
  refine ⟨d,hd,?_⟩
  filter_upwards [h.interior B,h.letters B hB,h.following B hB,hp.eventually hy,
    hp.eventually ht,hp.eventually h.small,hp.eventually h.scale.pos,
    hp.eventually (h.scale.zero.eventually_le_const one_pos),hp.eventually (h.tends.eventually he)]
    with s hi hl hf hy ht hx hy₁ hy₂ he hstep
  refine move_bound (hq' s) (hh (j s.1) (slot R j s)) (positive (hq s) hκ)
    (positive (hz (j s.1) (slot R j s)) hκ) hl hf hstep (H s) (H (after s)) (U s).1 k ?_
  intro hu
  have hb := he _ hx (y s.1^8) ⟨(pow_pos hy₁ _).le,pow_le_one₀ hy₁.le hy₂⟩ _
    hi.upper hi.lower hu
  rw [field,field,hi.step]
  exact hb.mono le_rfl le_rfl ((mul_le_mul_of_nonneg_left hy hC.le).trans ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement
end
