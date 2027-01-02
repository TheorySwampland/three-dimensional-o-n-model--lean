module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Lipschitz

/-! On either visit and before translation, the finite Taylor coordinate at the nearer cut is the renewal of the coordinate one cell deeper, up to an arbitrarily accurate composition error. -/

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

def point (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (m t j : ℕ) (x : X) :=
  (Ordinary.argument R t (-(j:ℤ))).partialSum (m+1) x

def error (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (d : ℕ → X) (m s i : ℕ) (y : X) :=
  point R m s i (d s + y) - (d (s-i) + point R m (s+1) i y)

theorem start (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (d : ℕ → X)
    {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (y : X) :
    error R d m s 0 y = 0 := by
  simp only [error,point,Nat.cast_zero,neg_zero,Ordinary.argument,ite_true,
    Move.id_jet _ hm,Nat.sub_zero,sub_self]

theorem active (h : Span f l w b s (fun u => i u+1)) (hw : PositiveScale l w)
    (hJ : Depth.Common l w J) (hn : (fun t => w (t+1)) =O[l] w) :
    ∀ᶠ u in f, i u+1 ≤ actual w J (s u + 1) := by
  filter_upwards [h.bound,h.visit.eventually (shared hw hJ hn b 1)] with u hi hu
  exact hi.trans hu.2

theorem edge (h : Span f l w b s (fun u => i u+1)) (hw : PositiveScale l w)
    (hR : Meet.Trajectory.Growth l (fun n => layer (R n))) (ht : Tendsto t f l)
    (h₀ : ∀ n, R n 0 = 0) (hy : y =O[f] (w ∘ s))
    (ht₀ : ∀ᶠ u in f, i u+1 ≤ actual w J (t u))
    {j : σ → ℕ} (hj : Tendsto j f l) (he : ∀ᶠ u in f, t u-(i u+1) = j u)
    (hv : BoundedCoeff l v) (hf : Follows l w J R v) {N m : ℕ} (hm : 2*N ≤ m) :
    (fun u => jet (renewal (v ∘ j)) m
      (fun u => point R m (t u) (i u+1) (y u)) u - point R m (t u) (i u) (y u))
      =O[f] fun u => w (s u)^N := by
  refine (h.compose hw hR ht h₀ hy (renewal_bound (bounded_reindex hv hj)) N m hm).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [ht.eventually (hf m),ht₀,he] with u hs ht he
  have hh := hs _ ht
  rw [he] at hh
  refine congrArg (fun z => jet (renewal (v ∘ j)) m (fun u => point R m (t u) (i u+1) (y u)) u - z) ?_
  change ((renewal v (j u)).comp (Ordinary.argument R (t u) (-((i u+1:ℕ):ℤ)))).partialSum
    (m+1) (y u) = _
  rw [point,FormalMultilinearSeries.partialSum,FormalMultilinearSeries.partialSum]
  exact sum_congr rfl fun k hk => congrArg (fun P => P (fun _ => y u))
    (hh k (Nat.le_of_lt_succ (mem_range.mp hk)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
