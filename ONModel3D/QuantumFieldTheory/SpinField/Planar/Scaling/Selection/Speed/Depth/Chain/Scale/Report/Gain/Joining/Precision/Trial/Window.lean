module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Family

/-! On every fixed finite cylinder the tilted experiment eventually
has an exact expression in terms of the original leaf sensors. The
testing window depends on the layer, never on the trial index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Filter Reference Carrier MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine)
open scoped Classical

variable {B U : Type} [Fintype B] {m N : ℕ}

def window (m N : ℕ) : ℕ → ℕ
  | 0 => N
  | k+1 => combine N (extent m k)

def baseRead (e : Growth.Experiment B m) (g : Word B N → ℝ) :
    ∀ i, Word B (window m N i) → ℝ
  | 0 => g
  | k+1 => fold e 0 k g

theorem baseRead_le (e : Growth.Experiment B m) {g : Word B N → ℝ}
    (hg : ∀ x, |g x| ≤ 1) (i : ℕ) : ∀ x, |baseRead e g i x| ≤ 1 := by
  cases i with
  | zero => exact hg
  | succ k => exact fold_abs e 0 k hg

variable {ι : Type} {l : Filter ι} {K : ℕ → Word B m → Law B}

theorem eventually_fold {e : ι → Growth.Experiment B m} (h : Growth.Prepared l e K)
    (i : ℕ) {g : Word B N → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    ∀ᶠ j in l, sample (e j) i (box N) g =
      sample (e j) 0 (box (window m N i)) (baseRead (e j) g i) := by
  cases i with
  | zero => exact .of_forall fun _ => rfl
  | succ k =>
    filter_upwards [h.ready 0 k N] with j hj
    simpa only [zero_add,window,baseRead] using sample_fold hj hg

variable [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Balance.Track B ρ J b G}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {f : Joining.Experiment.Family ι B ν m}

theorem eventually_ratio (h : Growth.Prepared l (f.trial t) K) (he : f.Expands l)
    (i : ℕ) {g : Word B N → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    ∀ᶠ j in l, ∃ hj : box (window m N i) ⊆ (f.layout j).leaf,
      sample (f.trial t j) i (box N) g =
        measureLeaf ν (f.rows j) (fun y => priceLeaf (f.prices j) y *
          initialRead J b hj (baseRead (f.trial t j) g i) y) /
            measureLeaf ν (f.rows j) (priceLeaf (f.prices j)) := by
  filter_upwards [eventually_fold h i hg,he.base (window m N i)] with j hj h₀
  exact ⟨h₀,hj.trans (sample_zero (f.rows j) t (f.prices j) f.free h₀
    (baseRead_le (f.trial t j) hg i))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
