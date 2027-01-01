module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Branch

/-! Transport arbitrary precision forward estimates to the moving interval and obtain a common bound for the drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap.Neighbor (Position)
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


open Placement (pair_eq transfer nonlinear_eq move_bound eq_defect)
open MeasureTheory

variable {V : Fields X Z} {T : Laws A X S} {ξ : X} {J : ℕ}

variable (h : Position l g y R j q Z x) (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)
    (b : Column g R β hc hκ hz hh D hN hs ξ Y F V T)

local notation "H" => field hκ hz Y V R j y x n J
local notation "G" => row F T R j y x n J
local notation "U" => force hc hκ hz Y F V T R j y x n J
local notation "S₁" => S ∘ j

open Actual.Polynomial (Converges)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts display)

local notation "H₀" => Placement.field hκ hz Y R j y x n
local notation "H₁" => Placement.field hκ hz V R j y x n
local notation "Q₀" => Placement.force hc hκ hz Y F R j y x n
local notation "Q₁" => branch hc hκ hz Y F V T R j y x n
local notation "W₀" => correction hc hκ hz Y V R j y x n

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η B : ℝ} {k : ℕ}

open Real (exp)
open NonGaussian

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

include h in
omit [NormedSpace ℝ X] in
theorem priced (hq : ∀ s, Lower (q s) κ) (hq' : ∀ s, Homogeneous (q s))
    (n P : ℕ) (hB : 0 < B) (R₀ : ℕ → X → ℕ → ℝ → Update.Layers A)
    (h₀ : ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in g,
      ∀ x, ‖x‖ ≤ 1 → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i < 2*R s, R s ≤ 2*i →
      ∀ ht : K.push (Z s i) = Z s (i+1),
      Source.Bound (Z s (i+1)) k d (C*exp (-(c*R s)))
        (Polynomial.residual (hh s i) (positive (hz s i) hκ) ht
          (Polynomial.field hκ (hz s) (Y s x) n t i) (Polynomial.field hκ (hz s) (Y s x) n t (i+1))
          (R₀ s x i t))) :
    ∃ d > (0:ℝ), ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      Source.Bound (q (after s)) k d (y s.1^P)
        (Stream.fieldError hq' hκ hq (Placement.field hκ hz Y R j y x n) s ht -
          summed (q (after s)) (R₀ (j s.1) (x s.1) (slot R j s) (y s.1^8))) := by
  obtain ⟨d,hd,c,hc',C,hC,he⟩ := h₀
  have hp := Residual.time_limit l y B
  have hy := Residual.subsidy h.scale h.room hc' (P+1)
  have ht := Residual.absorb_nat h.scale (Nat.lt_succ_self P) C
  refine ⟨d,hd,?_⟩
  filter_upwards [h.interior B,h.letters B hB,h.following B hB,hp.eventually hy,
    hp.eventually ht,hp.eventually h.small,hp.eventually h.scale.pos,
    hp.eventually (h.scale.zero.eventually_le_const one_pos),hp.eventually (h.tends.eventually he)]
    with s hi hl hf hy ht hx hy₁ hy₂ he hstep
  refine move_bound (hq' s) (hh (j s.1) (slot R j s)) (positive (hq s) hκ)
    (positive (hz (j s.1) (slot R j s)) hκ) hl hf hstep (Placement.field hκ hz Y R j y x n s)
      (Placement.field hκ hz Y R j y x n (after s)) (R₀ (j s.1) (x s.1) (slot R j s) (y s.1^8)) k ?_
  intro hu
  have hb := he _ hx (y s.1^8) ⟨(pow_pos hy₁ _).le,pow_le_one₀ hy₁.le hy₂⟩ _
    hi.upper hi.lower hu
  rw [Placement.field,Placement.field,hi.step]
  exact hb.mono le_rfl le_rfl ((mul_le_mul_of_nonneg_left hy hC.le).trans ht)

omit [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem drift_cast {p p' z z' : Letters A} (hp : ∀ V x, 0 < entries p V x)
    (hp' : ∀ V x, 0 < entries p' V x) (he : p = p') (hf : z = z') (hc : Meet.Mixing.Interior K)
    (n : ℕ) (H₃ V : Update.Layers A) :
    drift hc hp (z := z) n H₃ V = drift hc hp' (z := z') n H₃ V := by
  subst p' z'
  rfl

include h z b in
omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem drift_control (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Update.Ring.Step ν hc (Z s i) (Z s (i+1)) η)
    (hq : ∀ s, Lower (q s) κ) (hq' : ∀ s, Homogeneous (q s))
    (hk : 1 ≤ k) (P : ℕ) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∃ v : ℕ, ∀ᶠ s in slice l y B,
      Controlled (hq' (after s)) (positive (hq (after s)) hκ) k d
        (y s.1^(-(v:ℝ))) (y s.1^P) (W₀ s) := by
  have hm := moment_two (Stream.orders n) k
  obtain ⟨a,ha,h₁⟩ := field_price h (fun i => (z.stage i).tame z.built) hm n hB
  obtain ⟨c,hc',h₂⟩ := field_price h b.tame hm n hB
  obtain ⟨d,hd,hv⟩ := controlled (Residual.scale_slice h.scale B) hν hη hr m (Stream.orders n)
    k hk (lt_min ha hc')
  obtain ⟨v,h₃⟩ := hv P
  refine ⟨d,hd,v,?_⟩
  filter_upwards [h₁,h₂,h₃,h.interior B,h.letters B hB,h.following B hB,
    (Residual.time_limit l y B).eventually (h.tends.eventually ht)] with s h₁ h₂ h₃ hi hl hf hs
  have hstep := hs _ hi.upper
  rw [← hl,← hf] at hstep
  rw [correction,← drift_cast (positive (hq s) hκ) _ hl hf]
  exact h₃ hc (positive (hq s) hκ) _ _ hstep (h₁.mono le_rfl (min_le_left ..) le_rfl)
    (h₂.mono le_rfl (min_le_right ..) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
