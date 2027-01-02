module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Comparison

/-! A single bounded multiplier compares the complete forward table with the undisplaced table. It is chosen after fixing the discount and before any test of the output coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Asymptotics Finset Meet Meet.Green Selection.Path Selection.Path.Series
open Move Lag
open Lag.Recenter (Span room radius positive included inside pay_radius pay_room)
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {l : Filter ℕ} {w J : ℕ → ℝ}
    {b : ℕ} {s t i : σ → ℕ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y}
    {d : ℕ → X} {y : σ → X}

open Lag.Ordinary (Light Encodes)
open Lag.Recenter (Probe probe_span recover)
variable {k : ℕ}

theorem shifted [CompleteSpace Y] (hw : PositiveScale l w) (hk : k ≠ 0)
    (hv : BoundedCoeff l v) (hbase : ∀ s, origin (v s) = d s)
    (hd : d =O[l] w) {D : ℕ → Family ℕ X Y} (hc : ∀ s, ∃ L, ∀ i ≥ L, D i s = 0)
    (hD : Light l D) (hD' : Light l (fun i s => D i (s+1)))
    (hr : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w k n N b (Ordinary.centered D d m n))
    (hs : ∀ n N b : ℕ, OnWindow l w k n N b (jump D v n)) :
    ∃ P, Encodes k D P ∧ BoundedCoeff l P ∧
      Modulo l w v P (Move.read (Ordinary.repeated k) (D 0)) := by
  obtain ⟨P,he⟩ := Ordinary.encode k hc
  obtain ⟨S,hS⟩ := Ordinary.encode (longBlock k) hc
  have ht := longBlock_ne hk
  have hp := hS.bounded ht (hD _ (lag_rate_pos ht))
  have hn := hS.next.bounded ht (hD' _ (lag_rate_pos ht))
  have hb := he.bounded hk (hD _ (lag_rate_pos hk))
  have hb' := he.next.bounded hk (hD' _ (lag_rate_pos hk))
  have tr := he.translates hk (hS.all_centered hw hk (hd.trans_tendsto hw.zero) hp hn hr)
  have hm := close_jump he hk (all_jump hS hw hk hv hp hn hs)
  have h₀ : (fun s => origin (v s)) = d := funext hbase
  rw [← h₀] at hd tr
  have h := (hm.modulo v).trans (tr.transfer_modulo hb hb' hv hd hw)
  exact ⟨P,he,hb,full_modulo hw hk he h.symm⟩

variable (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n)
    (hnext : (fun t => w (t+1)) =O[l] w)
    (hR : Meet.Trajectory.Growth l (fun n => layer (R n)))
    (h₀ : ∀ n, R n 0 = 0) (hf : Forward l w J R v)
    (hd : d =O[l] w) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n)
    (ht : Tendsto (fun n => origin (v n).derivSeries) l (𝓝 0))
    (htr : Translates l w d v (fun t => v (t+1)))

include hw hJ hu hn hnext hR h₀ hf hd hv hbase ht htr
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem rebase (hp : BoundedCoeff l p) (htp : Translates l w d p (fun t => p (t+1)))
    (hk : k ≠ 0) (n N b : ℕ) :
    ∀ᶠ m in atTop, OnWindow l w k n N b
      (Ordinary.centered (lagCut w J (future R p)) d m n) := by
  refine Lag.Recenter.recover hw hk ?_ n N
  intro y hy M
  have h : Span (selected l w b ×ˢ ⊤) l w b
      (fun z : Probe X => z.1.1) (fun z => z.1.2) := probe_span X
  filter_upwards [values hw hJ hu hn hnext hR h₀ hf hd hv hbase ht htr h hy hp htp M]
    with m hm
  refine hm.congr' ?_ EventuallyEq.rfl
  filter_upwards [h.bound,h.visit.eventually (lagCut_pair hw hJ hnext b 1 (future R p))]
    with z hz he
  have hi := he z.1.2 (by omega)
  simp only [jet,hi.1,hi.2]

theorem positive_half [CompleteSpace Y] (hp : BoundedCoeff l p)
    (htp : Translates l w d p (fun t => p (t+1))) (hk : k ≠ 0) :
    ∃ P, Encodes k (lagCut w J (future R p)) P ∧ BoundedCoeff l P ∧
      Modulo l w v P (Move.read (Ordinary.repeated k) p) := by
  have hg := future_growth (J := J) hw hJ hR hp
  have hg' : Light l (fun i s => lagCut w J (future R p) i (s+1)) := by
    intro ε hε n
    obtain ⟨C,hC,h⟩ := hg ε hε n
    exact ⟨C,hC,(Contact.shifted hw hJ le_rfl).eventually h⟩
  have he := shifted hw hk hv hbase hd (lagCut_finite w J (future R p)) hg hg'
    (rebase hw hJ hu hn hnext hR h₀ hf hd hv hbase ht htr hp htp hk)
    (hf.jump hw hJ hnext p k)
  rwa [lagCut_zero,future_zero] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
