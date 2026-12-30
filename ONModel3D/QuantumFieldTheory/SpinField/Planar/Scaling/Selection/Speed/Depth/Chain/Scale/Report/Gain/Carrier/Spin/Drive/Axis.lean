module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Start
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reserve along the physical axis gives joint convergence
uniformly over every starting point in the comparison. The first
turn of the history starts one step before its first potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Real MeasureTheory Reference
open Selection.Meet (PositiveScale depth window)
open Variation (shifted)
open Recovery.Letter (Word)
open scoped Topology

variable {ι : Type} {F : Filter ι} {l l₀ : Filter ℕ} {a K : ι → ℕ}
    {w : ℕ → ℝ} {m R : ℕ} {L σ : ℝ}

def Spans (l : Filter ℕ) (F : Filter ι) (a K : ι → ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ᶠ n in l, P n) → ∀ᶠ s in F, ∀ i ≤ 3*K s+1, P (a s+i)

theorem Spans.pull (h : Spans l F a K) {ι' : Type} {G : Filter ι'} {f : ι' → ι}
    (hf : Tendsto f G F) :
    Spans l G (fun s => a (f s)) (fun s => K (f s)) :=
  fun P hp => hf.eventually (h P hp)

theorem Spans.slide (h : Spans l F a K) (hK : Tendsto K F atTop) (t : ℕ) :
    Tendsto (fun s : ι × ℕ => a s.1 + (s.2+t)) (Sweep.positions F K) l := by
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS => Sweep.position_eventually.mpr ?_
  filter_upwards [h (· ∈ S) hS,hK.eventually (eventually_ge_atTop t)] with s hs ht i hi
  exact hs (i+t) (by omega)

def origin (s : Test w L) (K : ℕ) : ℕ := ((s.1.1:ℤ)+s.1.2.val-K-1).toNat

theorem align (s : Test w L) (K : ℕ) (h : 0 < origin s K) (i : ℕ) :
    Depth.move (index s K i) s.1.1 = origin s K + (i+1) := by
  unfold origin at h ⊢
  unfold Depth.move index
  omega

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {p q : ℕ → ℤ → Letters A} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Detector A X}

theorem spans (hw : PositiveScale l₀ w) (hr : Reserve l₀ w) (hl : l ≤ l₀) (hm : 0 < m)
    (hp : PositiveScale (Gain.sample l w m L) (price E p q))
    (hσ : σ ∈ Set.Ioc (0:ℝ) (3/4)) (R : ℕ) :
    let K := depth (input E p q σ (w := w) (L := L)) R
    Spans l₀ (Gain.sample l w m L) (fun s => origin s (K s)) K := by
  intro K P hP
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  have ht : Tendsto (fun s : Test w L => s.1.1) (Gain.sample l w m L) l₀ :=
    (tendsto_comap.comp (Gain.first l w m L)).mono_right hl
  let W := L+2*size R*(4*m)
  filter_upwards [ht.eventually (hr.all hw hP W),Variation.sample_window hw' hm E p q L,
    depth_size hp hσ R] with s hs hw₁ hd i hi
  have hd' : ((3*K s+1:ℕ):ℝ) ≤ size R*(4*m*Meet.window w s.1.1) :=
    hd.trans (mul_le_mul_of_nonneg_left hw₁ (size_pos R).le)
  have hdist : Nat.dist s.1.1 (origin s (K s)+i) ≤ s.1.2.val.natAbs+2*(3*K s+1) := by
    unfold origin Nat.dist
    omega
  apply hs
  refine (Nat.cast_le.mpr hdist).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  unfold W
  linarith only [s.1.2.property,hd']

theorem Spans.align (h : Spans l F a K) (hl : l ≤ atTop) :
    ∀ᶠ s in F, 0 < a s := by
  filter_upwards [h (0 < ·) ((eventually_gt_atTop 0).filter_mono hl)] with s hs
  exact hs 0 (Nat.zero_le _)

omit [Fintype A] in
theorem line_layers (p : ℕ → Letters A) (s : Test w L) (K : ℕ) (h : 0 < origin s K) :
    line (Report.layers p) s K = fun i => p (origin s K+(i+1)) := by
  funext i
  rw [line,Report.layers,align s K h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
