module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Rate
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single logarithmic window works for all fixed spatial
exponents. Compare its translated centers with the original axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Real MeasureTheory Reference
open Selection.Meet (PositiveScale depth window)
open Variation (shifted)
open Recovery.Letter (Word)
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ} {m a k R : ℕ} {L σ B : ℝ}

def index (s : Test w L) (K i : ℕ) := s.1.2.val - (K:ℤ) + i

def line {T : Type*} (u : ℕ → ℤ → T) (s : Test w L) (K i : ℕ) := u s.1.1 (index s K i)

theorem index_succ (s : Test w L) (K i : ℕ) : index s K (i+1) = index s K i+1 := by
  unfold index
  omega

theorem line_move {T : Type*} (u : ℕ → ℤ → T) (s : Test w L) (K : ℕ)
    (t : ℤ) (ht : t.natAbs ≤ K) (i : ℕ) :
    line u s K ((t+K).toNat+i) = u s.1.1 (s.1.2.val+t+i) := by
  unfold line index
  congr 1
  omega

def size (R : ℕ) : ℝ := 3*((R:ℝ)+1)+1

theorem size_pos (R : ℕ) : 0 < size R := by unfold size; positivity

theorem price_power {T : Type*} {F : Filter T} {a : T → ℝ} (ha : PositiveScale F a) (hσ : 0 < σ) :
    PositiveScale F (fun s => a s^σ) := by
  refine ⟨ha.pos.mono fun s hs => Real.rpow_pos_of_pos hs _,?_⟩
  simpa only [Real.zero_rpow hσ.ne'] using ha.zero.rpow_const (p := σ) (.inr hσ.le)

theorem depth_size {T : Type*} {F : Filter T} {a : T → ℝ} (ha : PositiveScale F a)
    (hσ : σ ∈ Set.Ioc (0:ℝ) (3/4)) (R : ℕ) :
    ∀ᶠ s in F, ((3*depth (fun t => a t^σ) R s+1:ℕ):ℝ) ≤ size R*(1-log (a s)) := by
  filter_upwards [ha.pos,ha.zero.eventually_le_const one_pos,(price_power ha hσ.1).upper_depth R]
    with s hs hs' hd
  have hl := Real.log_nonpos hs.le hs'
  have hu : Meet.window (fun t => a t^σ) s ≤ 1-log (a s) := by
    unfold Meet.window
    rw [Real.log_rpow hs]
    nlinarith only [hl,hσ.2]
  unfold size
  push_cast
  linarith only [hd,mul_le_mul_of_nonneg_left hu (show 0 ≤ (R:ℝ)+1 by positivity),hl]

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {p q : ℕ → ℤ → Letters A} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Detector A X}

def input (E : Detector A X) (p q : ℕ → ℤ → Letters A) (σ : ℝ) (s : Test w L) := price E p q s^σ

theorem Along.entire {P : ℕ → ℤ → Prop} (h : Along l w P) (hw : PositiveScale l w) (hm : 0 < m)
    (hp : PositiveScale (Gain.sample l w m L) (price E p q))
    (hσ : σ ∈ Set.Ioc (0:ℝ) (3/4)) (R : ℕ) :
    ∀ᶠ s in Gain.sample l w m L, ∀ i ≤ 3*depth (input E p q σ) R s+1,
      P s.1.1 (index s (depth (input E p q σ) R s) i) := by
  have ht : Tendsto (fun s : Test w L => s.1.1) (Gain.sample l w m L) l :=
    tendsto_comap.comp (Gain.first l w m L)
  filter_upwards [ht.eventually (h (L+size R*(4*m))),Variation.sample_window hw hm E p q L,
    depth_size hp hσ R] with s hs hw' hd i hi
  let K := depth (input E p q σ) R s
  have h₁ : ((index s K i).natAbs:ℝ) ≤ s.1.2.val.natAbs+((3*K+1:ℕ):ℝ) := by
    exact_mod_cast (show (index s K i).natAbs ≤ s.1.2.val.natAbs+(3*K+1) by
      unfold index
      change i ≤ 3*K+1 at hi
      omega)
  apply hs
  refine h₁.trans ((add_le_add s.1.2.property
    (hd.trans (mul_le_mul_of_nonneg_left hw' (size_pos R).le))).trans_eq ?_)
  ring

theorem control (hp : PositiveScale (Gain.sample l w m L) (price E p q))
    (hσ : σ ∈ Set.Ioc (0:ℝ) (3/4)) (hB : size R ≤ B) (k a : ℕ) :
    ∀ᶠ s in Gain.sample l w m L, controls E p q k a σ B s →
      ∀ i ≤ 3*depth (input E p q σ) R s+1,
        let K := depth (input E p q σ) R s
        distance k a (line p s K i) (line q s K i) ≤ input E p q σ s := by
  filter_upwards [depth_size hp hσ R,hp.large] with s hd hs hc i hi K
  have h₀ : (((i:ℤ)-K).natAbs:ℝ) ≤ ((3*K+1:ℕ):ℝ) := by
    exact_mod_cast (show ((i:ℤ)-K).natAbs ≤ 3*K+1 by change i ≤ 3*K+1 at hi; omega)
  have hx := hc ((i:ℤ)-K) (h₀.trans (hd.trans
    (mul_le_mul_of_nonneg_right hB (zero_le_one.trans hs))))
  unfold line index
  rw [show s.1.2.val-(K:ℤ)+i = s.1.2.val+((i:ℤ)-K) by omega]
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
