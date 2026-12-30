module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Layer

/-! Entrywise passage of the interior energy estimate. For a fixed
box even the conditional boundary term is a finite sum with positive
denominators. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference Carrier
open Carrier.Contact (Words decays_limit)
open Carrier.Relative (Calibrated deviation)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open scoped Topology Classical

namespace Passage

variable {A : Type} {ι : Type*} {l : Filter ι}
    {f : ι → ∀ s, Word A s → ℝ} {g : ∀ s, Word A s → ℝ}
    {m n k : ℕ} {d D : ℝ}

theorem energies (hf : ∀ s y, Tendsto (fun i => f i s y) l (𝓝 (g s y))) (x : Word A n) :
    Tendsto (fun i => energy (f i) n x) l (𝓝 (energy g n x)) := by
  unfold energy
  exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => hf _ _

variable [Fintype A] [MeasurableSpace A] {p : ι → Letters A} {q : Letters A}

omit [Fintype A] in
theorem residual (hp : Words l p q) (hq : ∀ V x, 0 < entries q V x)
    (hf : ∀ s y, Tendsto (fun i => f i s y) l (𝓝 (g s y))) (x : Word A n) :
    Tendsto (fun i => Carrier.remainder (p i) (box n) (energy (f i) n) x)
      l (𝓝 (Carrier.remainder q (box n) (energy g n) x)) :=
  ((Real.continuousAt_log (hq (box n) x).ne').tendsto.comp (hp _ x)).sub (energies hf x)

theorem deviations (hp : Words l p q) (hq : ∀ V x, 0 < entries q V x)
    (hf : ∀ s y, Tendsto (fun i => f i s y) l (𝓝 (g s y))) (m : ℕ) (x : Word A n) :
    Tendsto (fun i => deviation (p i) m n (f i) x) l (𝓝 (deviation q m n g x)) := by
  unfold deviation boundary border
  refine (residual hp hq hf x).sub (tendsto_finsetSum _ fun y _ => ?_)
  unfold Carrier.inside
  exact ((hp _ y).div (hp _ _) (hq _ _).ne').mul (residual hp hq hf y)

variable [MeasurableSingletonClass A]

theorem calibrated [l.NeBot] (hp : Words l p q) (h₀ : ∀ i V x, 0 < entries (p i) V x)
    (hq : ∀ V x, 0 < entries q V x) (hk : 0 < k)
    (hf : ∀ s y, Tendsto (fun i => f i s y) l (𝓝 (g s y)))
    (h : ∀ᶠ i in l, Calibrated (p i) k d D (f i)) : Calibrated q k d D g := by
  refine ⟨decays_limit hp h₀ hq (by omega) (h.mono fun _ hi => hi.decays) hf,?_⟩
  intro hq' m n hm hn
  have ht : Tendsto (fun i => (table (p i) (h₀ i) (box n)).mean
      (fun y => |deviation (p i) m n (f i) y|^k)) l
      (𝓝 ((table q hq' (box n)).mean (fun y => |deviation q m n g y|^k))) := by
    unfold UniqueCFT.Report.Law.mean
    exact tendsto_finsetSum _ fun y _ => (hp _ y).mul ((deviations hp hq hf m y).abs.pow k)
  exact le_of_tendsto ht (h.mono fun i hi => hi.tail (h₀ i) m n hm hn)

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
