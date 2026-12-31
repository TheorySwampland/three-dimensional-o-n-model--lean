module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Scale.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The square of the small physical hole is still much larger
than the mesh throughout a deep visit. In particular, every
integer threshold in the annulus estimates is met there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Critical Filter NonGaussian Real Set MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Peak Peak.Curvature Peak.Wall
open Primitive (Control Family)
open Rigid.Special.Source (visit_primitive)
open Rigid.Special.Source.Lattice (Window)
open Rigid.Special.Source.Lattice renaming frame → sampled
open Rigid.Special.Source.Reference (outer Ward TraceBound)
open scoped Topology

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : State} {V : ℝ → Fin 3 → Observable} {X : ℝ → ℝ → ℝ → Observable}
    {g : Control} {u : Ultrafilter ℕ} {h s d : ℝ}

open Shell (δ)
variable {B p : ℝ}

theorem deep {Q : Sample → Prop}
    (h : ∀ z : ℕ → Sample, (∀ i, Sample.Valid E (z i)) →
      Tendsto (Sample.depth ∘ z) atTop atTop → Tendsto (Sample.ν ∘ z) atTop (𝓝 0) →
      ∀ᶠ i in atTop, Q (z i)) :
    ∃ ε > (0:ℝ), ∃ N : ℝ, ∀ y : Sample, Sample.Valid E y →
      N ≤ y.depth → y.ν ≤ ε → Q y := by
  by_contra! hh
  have bad (i : ℕ) := hh (1/((i:ℝ)+1)) (by positivity) i
  choose z hz ht hv hf using bad
  have ht' : Tendsto (Sample.depth ∘ z) atTop atTop :=
    tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hv' : Tendsto (Sample.ν ∘ z) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hz i).1.1.le) hv tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi⟩ := (h z hz ht' hv').exists
  exact hf i hi

theorem fine (S : Shell ν B g) (V : ℝ → Fin 3 → Observable) (X : ℝ → ℝ → ℝ → Observable)
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hd : 0 < d) (hg : 16*d ≤ g.c) :
    ∀ᶠ i in atTop,
      let y := z i
      let l := exp (-(d*atStep E y))
      (atSample ν V X y (l^2)).Ready S.P l ∧
        (S.N:ℝ) ≤ δ*l*exp y.j ∧ S.E.N ≤ Count.inner (exp y.j) l ∧ exp (y.L-y.j) ≤ l := by
  have hm := tendsto_atStep hz ht
  have h₀ := tendsto_exp_atTop.comp (tendsto_atTop_mono
    (fun i => min_le_left (z i).L _) ht)
  have hl := tendsto_exp_neg_atTop_nhds_zero.comp (hm.const_mul_atTop hd)
  have hu := (hl.const_mul S.P.U)
  rw [mul_zero] at hu
  have hδ : 0 < δ := by unfold δ; norm_num
  filter_upwards [hm.eventually_ge_atTop 0,hl.eventually_le_const
    (by norm_num : (0:ℝ) < 1/8),hu.eventually_le_const one_pos,
    h₀.eventually_ge_atTop (S.P.size:ℝ),h₀.eventually_ge_atTop (S.N/δ),
    h₀.eventually_ge_atTop (64*(S.E.N:ℝ))] with i hi hs hu' h₁ h₂ h₃
  intro y l
  have he : 2*d ≤ 1 := by linarith only [hd,hg,g.small]
  have ht' : atStep E y ≤ (y.j:ℝ)-y.L := (min_le_right ..).trans (min_le_left ..)
  have ha : 2*d*atStep E y ≤ atStep E y := mul_le_of_le_one_left hi he
  have h₄ : exp y.L ≤ l^2*exp y.j := by
    unfold l
    rw [sq,← exp_add,← exp_add,exp_le_exp]
    linarith only [ha,ht']
  have h₅ : 0 < l := exp_pos _
  have h₆ : l ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le hi))
  have h₇ := h₄.trans (mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right h₅.le h₆ : l^2 ≤ l) (exp_pos _).le)
  refine ⟨⟨Nat.cast_nonneg _,pow_pos h₅ _,h₁.trans h₄,?_,?_⟩,?_,Nat.le_floor ?_,?_⟩
  · change S.P.U * l^2 ≤ l
    rw [sq,← mul_assoc]
    exact mul_le_of_le_one_left h₅.le hu'
  · change l ≤ 1/8 at hs
    linarith only [hs]
  · rw [mul_assoc]
    exact (div_le_iff₀' hδ).mp (h₂.trans h₇)
  · linarith only [h₃.trans h₇]
  · rw [exp_sub,div_le_iff₀ (exp_pos _)]
    exact h₇

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
