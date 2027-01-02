module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Recover

/-! The same full lower analytic row is read at both physical times. Composition, translation and a bounded polynomial perturbation all use one Taylor order. -/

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

variable [NormedSpace ℝ X] {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y} {d : ℕ → X}
    {y : σ → X} {t : σ → ℕ}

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

theorem values (h : Span f l w b s i) (hy : y =O[f] (w ∘ s))
    (hp : BoundedCoeff l p) (htp : Translates l w d p (fun t => p (t+1))) (N : ℕ) :
    ∀ᶠ m in atTop, (fun u =>
      jet (fun u => Ordinary.action R p (i u) (s u+1)) m y u -
      jet (fun u => Ordinary.action R p (i u) (s u)) m (fun u => d (s u) + y u) u)
      =O[f] fun u => w (s u)^N := by
  let j := fun u => s u - i u
  let j' := fun u => j u + 1
  let s' := fun u => s u + 1
  let z := fun u => d (s u) + y u
  let x := fun m u => point R m (s u) (i u) (z u)
  let y' := fun m u => point R m (s' u) (i u) (y u)
  let a := w ∘ s
  have ha := h.scale hw
  have hs := h.visit
  have hs' : Tendsto s' f l := (Contact.shifted hw hJ le_rfl).comp hs
  have hj : Tendsto j f l := h.earlier hw hJ
  have hj' : Tendsto j' f l := (Contact.shifted hw hJ le_rfl).comp hj
  have hz : z =O[f] a := (hd.comp_tendsto hs).add hy
  have hx (m) : x m =O[f] room a := h.image hw hR hs h₀ hz m
  have hy' (m) : y' m =O[f] room a := h.image hw hR hs' h₀ hy m
  have hp' : BoundedCoeff l (fun t => p (t+1)) :=
    bounded_reindex hp (Contact.shifted hw hJ le_rfl)
  filter_upwards [h.evaluate hw hJ hu hn hd hp hp' htp (Eventually.of_forall hy') N,
    iterate hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr h hy N,
    eventually_ge_atTop (2*N+1)] with m hm he hM
  let z' := fun u => d (j u) + y' m u
  have hz' : z' =O[f] room a := (h.displacement hw hJ hu hn hd).add (hy' m)
  have h₁ := h.compose hw hR hs h₀ hz (bounded_reindex hp hj) N m (by omega)
  have h₂ := h.compose hw hR hs' h₀ hy (bounded_reindex hp hj') N m (by omega)
  have h₃ := (jet_lipschitz ha (bounded_reindex hp hj) (hx m) hz' (by omega : 1 ≤ m)).trans he
  refine (((hm.sub h₃).add h₁).sub h₂).congr' ?_ EventuallyEq.rfl
  filter_upwards [h.before hw hJ hl] with u hi
  have ht : move (-(i u:ℤ)) (s u) = j u := by unfold move j; omega
  have ht' : move (-(i u:ℤ)) (s u+1) = j' u := by unfold move j' j; omega
  simp only [jet,Ordinary.action,ht,ht',Function.comp_apply,row,point,z',x,y',j',s',z]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
