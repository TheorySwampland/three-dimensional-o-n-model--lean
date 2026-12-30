module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Locate all finite measurements at translated centers and keep
the calibration of the full comparison segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Real MeasureTheory Reference
open Selection.Meet (PositiveScale depth window)
open Variation (shifted)
open Recovery.Letter (Word)
open Gain.Interior (Interval Available)
open Selection.Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

theorem on_good {ι : Type} {l : Filter ι} {P Q : ι → Prop} {R : ℝ → ι → Prop}
    (h : ∀ᶠ s in l, Q s)
    (u : ∀ {σ : Type} {F : Filter σ} [F.NeBot] {f : σ → ι}, Tendsto f F l →
      (∀ s, P (f s)) → (∀ s, Q (f s)) → ∃ C > (0:ℝ), ∀ᶠ s in F, R C (f s)) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, P s → R C s := by
  let f : {s // P s ∧ Q s} → ι := Subtype.val
  have hh : ∃ C > (0:ℝ), ∀ᶠ s in comap f l, R C (f s) := by
    by_cases h' : (comap f l).NeBot
    · exact u tendsto_comap (fun s => s.property.1) (fun s => s.property.2)
    have he : comap f l = ⊥ := by
      by_contra hz
      exact h' ⟨hz⟩
    rw [he]
    exact ⟨1,one_pos,eventually_bot⟩
  obtain ⟨C,hC,he⟩ := hh
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_comap.mp he] with s hs hu hp
  exact hu ⟨s,hp,hs⟩ rfl

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {w : ℕ → ℝ} {L σ B C κ ε : ℝ} {m b R : ℕ}
    {p q : ℕ → ℤ → Letters A} {v : Letters A} {K : Channel (width b) A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Detector A X} {hc : Meet.Mixing.Interior K} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {β : Group3 →* Equiv.Perm A} {f g : ℕ → ℤ → ∀ r, Word A r → ℝ}

def reading (E : Detector A X) (p q : ℕ → ℤ → Letters A) (s : Test w L) (t : ℤ) :=
  gap E p q s.1.1 (s.1.2.val+t)

omit [MeasurableSingletonClass A] in
theorem reading_zero (E : Detector A X) (p q : ℕ → ℤ → Letters A) (s : Test w L) :
    reading E p q s 0 = signal E p q s := by rw [reading,add_zero,signal]

theorem measured (h : Available ν hc ε l w q) (hp : Track l w K v p κ) (hq : Track l w K v q κ)
    (hw : PositiveScale l w) (hm : 0 < m) (hR : 0 < R)
    (hσ : σ ∈ Set.Ioc (0:ℝ) (3/4)) (hC : 0 < C) (hB : 2*C ≤ B)
    (E : Detector A X) (L : ℝ) (L₀ k a : ℕ) (t : ℤ) :
    ∀ᶠ s in Gain.sample l w m L, controls E p q k a σ B s →
      let y := input E p q σ (w := w) (L := L)
      let u := depth y R s
      let j := (t+u).toNat
      reading E p q s t = E.read (line p s u j)-E.read (line q s u j) ∧
        ∀ T : ℕ, (T:ℝ) ≤ C*(1-log (y s)) →
          Interval ν hc κ ε L₀ T k a (y s) (fun i => line p s u (j+i))
            (fun i => line q s u (j+i)) := by
  have ha := Gain.price_scale hp hq hw E m L
  have hy := price_power ha hσ.1
  have ht := ha.window_top.const_mul_atTop hC
  filter_upwards [h.along L₀ hw hm E L hC k a σ hp hq,
    (Sweep.growing hy hR).eventually (eventually_ge_atTop t.natAbs),
    ht.eventually (eventually_ge_atTop (t.natAbs:ℝ)),ha.pos,ha.zero.eventually_le_const one_pos]
    with s hs hu h₀ hx hx' hctrl y u j
  have hl := Real.log_nonpos hx.le hx'
  have hs' : controls E p q k a σ (2*C) s := by
    intro i hi
    exact hctrl i (hi.trans (mul_le_mul_of_nonneg_right hB (by linarith only [hl])))
  have h₁ : t.natAbs ≤ u := hu
  constructor
  · have he (z : ℕ → ℤ → Letters A) : line z s u j = z s.1.1 (s.1.2.val+t) := by
      simpa only [Nat.add_zero,Nat.cast_zero,add_zero] using line_move z s u t h₁ 0
    rw [he p,he q]
    rfl
  intro T hT
  have hT' : (T:ℝ) ≤ C*(1-log (price E p q s)) := by
    refine hT.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    change 1-log (price E p q s^σ) ≤ _
    rw [Real.log_rpow hx]
    nlinarith only [hl,hσ.2]
  unfold j
  simp_rw [line_move p s u t h₁,line_move q s u t h₁]
  exact hs hs' t h₀ T hT'

theorem Source.finite [Nonempty A] (a : Source β K l w p q f g) (k : ℕ) (hk : 1 ≤ k) (hκ : 0 < κ)
    (hp : Track l w K v p κ) (hq : Track l w K v q κ) (hw : PositiveScale l w) (hm : 0 < m) :
    ∃ d₀ > (0:ℝ), ∃ D > (0:ℝ), ∀ d ≤ d₀, ∀ R : ℕ, ∀ σ ∈ Set.Ioc (0:ℝ) (3/4),
    ∀ E : Detector A X, ∀ L : ℝ, ∀ᶠ s in Gain.sample l w m L,
      let n := depth (input E p q σ) R s
      let F := family β f
      let G := family β g
      Relative.Budget k d D (3*n+1) (line p s n) (line F s n) ∧
      Relative.Budget k d D (3*n+1) (line q s n) (line G s n) ∧
      ∀ i ≤ 3*n+1, Decays (line q s n i) (2*k) d (2*D+D) (line (contrast p q F G) s n i) := by
  obtain ⟨d₀,hd₀,D,hD,hb⟩ := a.budget k hk
  refine ⟨d₀,hd₀,D,hD,?_⟩
  intro d hd R σ hσ E L
  have ht : Tendsto (fun s : Test w L => s.1.1) (Gain.sample l w m L) l :=
    tendsto_comap.comp (Gain.first l w m L)
  filter_upwards [hb.entire hw hm (Gain.price_scale hp hq hw E m L) hσ R,
    ht.eventually a.left.homogeneous,ht.eventually a.right.homogeneous] with s hs hp' hq' n F G
  refine ⟨⟨fun _ => hp' _,fun i hi => (hs i hi.le).1.mono hd le_rfl⟩,
    ⟨fun _ => hq' _,fun i hi => (hs i hi.le).2.mono hd le_rfl⟩,?_⟩
  intro i hi
  exact Tier.variation_decays (positive (hp.floor _ _) hκ) (positive (hq.floor _ _) hκ)
    (by omega) ((hs i hi).1.mono hd le_rfl).decays ((hs i hi).2.mono hd le_rfl).decays

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
