module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Recover
import Mathlib.Tactic.Abel

/-! Transport the entire finite Taylor measurement to a later visit. The cost of the geometric accumulation is fixed before choosing the order of re-expansion. -/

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
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y}
    {d : ℕ → X} {y : σ → X}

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

theorem iterate (h : Span f l w b s i) (hy : y =O[f] (w ∘ s)) (N : ℕ) :
    ∀ᶠ m in atTop, (fun u => error R d m (s u) (i u) (y u)) =O[f] fun u => w (s u)^N := by
  let j := fun z : σ × ℕ => min z.2 (i z.1 - 1)
  have hfst : Tendsto Prod.fst (f.curry (⊤ : Filter ℕ)) f := by
    intro Q hQ
    exact eventually_curry_iff.mpr ((show ∀ᶠ u in f, u ∈ Q from hQ).mono
      fun _ hu => Eventually.of_forall fun _ => hu)
  have h' : Span (f.curry ⊤) l w b (s ∘ Prod.fst) (fun z => j z+1) := by
    refine ⟨h.visit.comp hfst,?_⟩
    filter_upwards [hfst.eventually h.bound] with z hz
    unfold j
    rw [Function.comp_apply]
    omega
  have hh := step hw hJ hu hn hnext hR h₀ hf hd hv hbase ht htr h'
    (hy.comp_tendsto hfst) (b+2+N)
  filter_upwards [hh,eventually_ge_atTop 1] with m hm h₁
  refine (IsBigO.of_norm_eventuallyLE ?_).trans (h.cost hw N)
  filter_upwards [eventually_curry_iff.mp hm,h.visit.eventually hw.pos] with u hu hp
  apply Recenter.geometric (e := fun n => error R d m (s u) n (y u)) (pow_nonneg hp.le _) (start R d h₁ (s u) (y u))
  intro k hk
  have he : j (u,k) = k := min_eq_left (show k ≤ i u - 1 by omega)
  have hh := eventually_top.mp hu k
  rw [he] at hh
  exact hh


theorem values (h : Span f l w b s i) (hy : y =O[f] (w ∘ s))
    (hp : BoundedCoeff l p) (htp : Translates l w d p (fun t => p (t+1))) (N : ℕ) :
    ∀ᶠ m in atTop, (fun u =>
      jet (fun u => future R p (i u) (s u+1)) m y u -
      jet (fun u => future R p (i u) (s u)) m (fun u => d (s u) + y u) u)
      =O[f] fun u => w (s u)^N := by
  let j := fun u => s u+i u
  let j' := fun u => j u+1
  let s' := fun u => s u+1
  let z := fun u => d (s u)+y u
  let x := fun m u => point R m (s u) (i u) (z u)
  let y' := fun m u => point R m (s' u) (i u) (y u)
  let a := w ∘ s
  have ha := h.scale hw
  have hs := h.visit
  have hs' : Tendsto s' f l := (Contact.shifted hw hJ le_rfl).comp hs
  have hj : Tendsto j f l := later h hw hJ
  have hj' : Tendsto j' f l := (Contact.shifted hw hJ le_rfl).comp hj
  have hz : z =O[f] a := (hd.comp_tendsto hs).add hy
  have hx (m) : x m =O[f] room a := point_image h hw hR hs h₀ hz m
  have hy' (m) : y' m =O[f] room a := point_image h hw hR hs' h₀ hy m
  have hp' : BoundedCoeff l (fun t => p (t+1)) :=
    bounded_reindex hp (Contact.shifted hw hJ le_rfl)
  filter_upwards [evaluate h hw hJ hu hn hd hp hp' htp (Eventually.of_forall hy') N,
    iterate hw hJ hu hn hnext hR h₀ hf hd hv hbase ht htr h hy N,
    eventually_ge_atTop (2*N+1)] with m hm he hM
  let z' := fun u => d (j u) + y' m u
  have hz' : z' =O[f] room a := (offset h hw hJ hu hn hd).add (hy' m)
  have h₁ := compose h hw hR hs h₀ hz (bounded_reindex hp hj) N m (by omega)
  have h₂ := compose h hw hR hs' h₀ hy (bounded_reindex hp hj') N m (by omega)
  have h₃ := (Recenter.jet_lipschitz ha (bounded_reindex hp hj) (hx m) hz'
    (by omega : 1 ≤ m)).trans he
  refine (((hm.sub h₃).add h₁).sub h₂).congr_left fun u => ?_
  have hv : move (i u:ℤ) (s u) = j u := by unfold move j; omega
  have hv' : move (i u:ℤ) (s u+1) = j' u := by unfold move j' j; omega
  simp only [jet,future,Clock.signed,hv,hv',Function.comp_apply,row,point,z',x,y',j',s',z]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
