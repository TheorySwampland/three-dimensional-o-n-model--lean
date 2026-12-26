module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Absolute.Basic

/-! The two choices of dose use one family of radii at every step.
The error budget depends only on absolute time and hence is shared
by both transfers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Filter Collision.Evolution
open Cloud (Stage cluster)
open Collision.Ring (Stack)
open Replica.Free (Legs)
open scoped Topology

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {b : ℕ → ℝ}
  {Δ t ε α γ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {e : Bool} {k : ℕ}

private theorem start (hs : Fits Q A S) (e : Bool) (k d : ℕ) (v : ℝ × ℝ) :
    Result Q A S (Cloud.pure S) e k d v (fun _ => v) 0 0 where
  prob := average_pure S
  fit R hR := by rwa [Cloud.mem_pure.mp hR]
  spent R hR := by rw [Cloud.mem_pure.mp hR,zero_add]
  bound := by
    intro p
    filter_upwards with c
    filter_upwards with a P N _ _
    rw [value,Cloud.sum_pure,sub_self,abs_zero]

private theorem extend (hs : Fits Q A S) (h : Input ν X z μ Δ) (hu : UnitCovariance μ Δ)
    (hb : CollisionLaw μ Δ b) (hr : Rates ν z Δ b e k α γ)
    (ht : Q.M * |t| ≤ 1/16) (ht' : Q.M * |t| + S.total Q.M ≤ Q.T)
    (d : ℕ) (hε : 0 < ε) (p : Bool) :
    ∀ᶠ B in Lower.fan, ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs},
      Fresh A e c a.2 P N → P.length+N.length ≤ d → ∀ v : ℝ × ℝ,
      |Lower.mean B (fun r => channel ν z (useStack p (add S e Δ t r)) e k v a P N) -
        channel ν z (useStack p S) e k (advance e α (time p t) v) a P N| ≤
          2 * size v * (cost Q A (k+k+2+d) * t^2 + ε) := by
  have hf := use_fits hs p
  obtain ⟨c,hd,hc⟩ := hf.room
  have he := advance_step (t := time p t) hf h hu hb hr hc hd
    (by rwa [time_abs]) (by rwa [time_abs,use_total]) d hε
  have hsq : (time p t)^2 = t^2 := by rw [← sq_abs (time p t),time_abs,sq_abs]
  simp only [use_add, ← hsq]
  filter_upwards [eventually_curry_iff.mp he] with B hB
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hc.pos)] with c' hc'
  filter_upwards [hB] with a ha P N hP hn
  exact ha (hP.mono hc') hn

theorem evolve (hs : Fits Q A S) (h : Input ν X z μ Δ) (hu : UnitCovariance μ Δ)
    (hb : CollisionLaw μ Δ b) (hr : Rates ν z Δ b e k α γ)
    (d n : ℕ) (v : ℝ × ℝ) (hε : 0 < ε) (ht : Q.M * |t| ≤ 1/16)
    (hT : (n : ℝ) * (Q.M * |t|) + S.total Q.M ≤ Q.T) :
    ∃ D : Ensemble, Result Q A S D e k d v (fun p => (advance e α (time p t))^[n] v)
      (error n t v (cost Q A (k+k+2+d) * t^2 + ε)) (n * (Q.M * |t|)) := by
  induction n generalizing S with
  | zero =>
    refine ⟨Cloud.pure S,?_⟩
    simpa only [Function.iterate_zero_apply,error,Nat.cast_zero,zero_mul] using start hs e k d v
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hT
    have ht' : Q.M * |t| + S.total Q.M ≤ Q.T := by
      linarith only [hT,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (mul_nonneg Q.capacity.1.le (abs_nonneg t))]
    obtain ⟨B,hB,hf,he⟩ := ((Lower.tendsto_card.eventually (eventually_gt_atTop 0)).and
      ((Lower.fan_all (hs.add e ht ht')).and
        (eventually_all.mpr (extend hs h hu hb hr ht ht' d hε)))).exists
    have hi (r) (hmem : r ∈ B) := ih (hf r hmem) (by
      rw [add,Stack.push_total,← add_assoc]
      exact hT)
    choose! D hD using hi
    refine ⟨average B D,average_of_average hB (fun r hmem => (hD r hmem).prob),?_,?_,?_⟩
    · intro W hW
      obtain ⟨r,hr',hw⟩ := average_mem hW
      exact (hD r hr').fit W hw
    · intro W hW
      obtain ⟨r,hr',hw⟩ := average_mem hW
      rw [(hD r hr').spent W hw,add,Stack.push_total,Nat.cast_succ,add_mul,one_mul,add_assoc]
    · intro p
      have hE := add_nonneg (mul_nonneg (cost_nonneg Q A (k+k+2+d)) (sq_nonneg t)) hε.le
      filter_upwards [he p,(eventually_all_finset B).mpr fun r hmem => (hD r hmem).bound p]
        with c hstep hall
      filter_upwards [hstep,(eventually_all_finset B).mpr hall] with a ha hi P N hp hn
      have hav := mean_bound (f := fun r => value p (D r) ν z e k v a P N)
        (g := fun r => channel ν z (useStack p (add S e Δ t r)) e k
          ((advance e α (time p t))^[n] v) a P N)
        hB (fun r hmem => hi r hmem hp hn)
      rw [value,sum_average,Function.iterate_succ_apply']
      have hstep' := error_succ hr.nonneg hr.upper e (time p t) v n hE
      simp only [error,time_abs] at hstep'
      exact (abs_sub_le _ _ _).trans ((add_le_add hav (ha hp hn _)).trans hstep')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
