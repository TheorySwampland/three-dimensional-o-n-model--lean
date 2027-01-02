module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Action

/-! Simultaneous recentering for every retained ordinary measurement. The final interval may be narrowed after the same physical jet has been chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Meet.Green Selection.Path Selection.Path.Series
open Selection.Path.Move
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ} {X : Type} [NormedAddCommGroup X]
    {l : Filter ℕ} {w J : ℕ → ℝ} {b : ℕ} {s i : σ → ℕ}
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)

variable [NormedSpace ℝ X] {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y} {d : ℕ → X}
    {y : σ → X} {t : σ → ℕ}

theorem narrowed {g : Filter ℕ} {J₀ : ℕ → ℝ}
    (hf : Follows g w J₀ R v) (hl : l ≤ g)
    (hN : ∀ᶠ s in l, actual w J s ≤ actual w J₀ s) : Follows l w J R v := by
  intro n
  filter_upwards [(hf n).filter_mono hl,hN] with s hs h i hi
  exact hs _ (hi.trans h)

theorem next {D : ℕ → Family ℕ X Y} (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (h : Ordinary.Light l D) : Ordinary.Light l (fun i s => D i (s+1)) := by
  intro ε hε n
  obtain ⟨C,hC,h₀⟩ := h ε hε n
  exact ⟨C,hC,(Contact.shifted hw hJ le_rfl).eventually h₀⟩

open Selection.Path.Secant (derivative)

variable (hw : PositiveScale l w) (hJ : Depth.Common l w J) (hl : l ≤ atTop)
    (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n)
    (hnext : (fun t => w (t+1)) =O[l] w)
    (hR : Meet.Trajectory.Growth l (fun n => layer (R n)))
    (h₀ : ∀ n, R n 0 = 0) (hf : Follows l w J R v)
    (hd : d =O[l] w) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n)
    (ht : Tendsto (fun n => origin (v n).derivSeries) l (𝓝 0))
    (htr : Translates l w d v (fun t => v (t+1)))

include hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem centered (hp : BoundedCoeff l p) (htp : Translates l w d p (fun t => p (t+1)))
    {k : ℕ} (hk : k ≠ 0) (n N b : ℕ) :
    ∀ᶠ m in atTop, OnWindow l w k n N b
      (Ordinary.centered (lagCut w J (Ordinary.action R p)) d m n) := by
  refine recover hw hk ?_ n N
  intro y hy M
  have h : Span (selected l w b ×ˢ ⊤) l w b
      (fun z : Probe X => z.1.1) (fun z => z.1.2) := probe_span X
  filter_upwards [values hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr h hy hp htp M]
    with m hm
  refine hm.congr' ?_ EventuallyEq.rfl
  filter_upwards [h.bound,h.visit.eventually (lagCut_pair hw hJ hnext b 1 (Ordinary.action R p))]
    with z hz he
  have hi := he z.1.2 (by omega)
  simp only [jet,hi.1,hi.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
