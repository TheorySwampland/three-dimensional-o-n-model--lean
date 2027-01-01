module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Position

/-! Field and row equations away from the prescribed detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor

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


open Placement (field row force pair_eq transfer nonlinear_eq move_bound eq_defect)
open MeasureTheory

variable (h : Position l g y R j q Z x)
    (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)

local notation "H" => field hκ hz Y R j y x n
local notation "G" => row F R j y x n
local notation "U" => force hc hκ hz Y F R j y x n
local notation "S₁" => S ∘ j


include h z

theorem symmetric (B : ℝ) : ∀ᶠ s in slice l y B, Update.Invariant β (H s) := by
  filter_upwards [h.interior B,(Residual.time_limit l y B).eventually
    (h.tends.eventually (Polynomial.Series.equations z n))] with s h₁ h₂
  exact (h₂ (x s.1) (y s.1^8)).1 _ h₁.upper.le

theorem reverse [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] (hq : ∀ s, Lower (q s) κ) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ s in slice l y B, Stream.rowError hc hκ hq (S := S₁) H G s = (U s).2 := by
  filter_upwards [h.interior B,h.letters B hB,(Residual.time_limit l y B).eventually
    (h.tends.eventually (Polynomial.Series.equations z n))] with s h₁ h₂ h₃
  rw [Stream.rowError,eq_defect _ (hz (j s.1) (slot R j s)) h₂,Stream.pair,row,row,h₁.step]
  exact (h₃ (x s.1) (y s.1^8)).2.1 _ h₁.upper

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

theorem converges (B : ℝ) (hB : 0 < B) :
    ∀ᶠ s in slice l y B, HasSum
      (fun v => (Hilbert.tests (q (after s))).expand (box v) ((U s).1 v))
      (summed (q (after s)) (U s).1) := by
  have he := eventually_all.mpr fun i : Fin n => Polynomial.Series.source_converges z i.val
  have hp := Residual.time_limit l y B
  filter_upwards [h.interior B,h.following B hB,hp.eventually h.small,
    hp.eventually (h.tends.eventually he)] with s hi hq hx he
  let a (i : Fin n) := (y s.1^8)^(i.val+1)
  have hc (i : Fin n) := he i _ hx _ hi.upper
  unfold Polynomial.Converges at hc
  have ht := hasSum_sum (s := univ) fun i _ => (hc i).const_smul (a i)
  rw [hq]
  simp only [force,Polynomial.force,Jet.curve,Prod.fst_sum,Prod.smul_fst]
  rw [Polynomial.Converges.sum (fun i : Fin n => he i _ hx _ hi.upper) a]
  refine ht.congr_fun fun v => ?_
  simp only [a,Finset.sum_apply,Pi.smul_apply,← Meet.Correction.expand_apply,map_sum,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end
