module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Advance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Push
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Absolute.Basic

/-! The two choices of dose use one family of returning radii at every step.
The error budget depends only on absolute time and hence is shared
by both transfers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired

open Collision Filter Collision.Evolution
open Return (Tail)
open Cloud (Stage)
open Collision.Coupled (useStack time use_add_at use_total use_fits_at time_abs)
open Collision.Ring (Stack)
open Replica.Free (Legs)
open scoped Topology

section

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {q : Cycle}
  {Γ : Ring.Gauge} {t ε α γ : ℝ} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack} {e : Bool} {k : ℕ}

private theorem start (U : Tail) (hs : FitsAt Q A S) (e : Bool) (k d : ℕ) (v : ℝ × ℝ) :
    ResultAt U Q A S (Cloud.pure S) e k d v (fun _ => v) 0 0 where
  prob := average_pure S
  fit R hR := by rwa [Cloud.mem_pure.mp hR]
  spent R hR := by rw [Cloud.mem_pure.mp hR,zero_add]
  bound := by
    intro p
    filter_upwards with c
    filter_upwards with a P N _ _
    rw [Coupled.value,Cloud.sum_pure,sub_self,abs_zero]

private theorem extend (hs : FitsAt Q A S) (h : SelectedAt ν X z μ Γ q) (hQ : Flow.Ready q Q)
    (hr : Flow.RatesAt q ν z Γ (unitReading μ) e k α γ)
    (ht : Q.M * |t| ≤ 1/16) (ht' : Q.M * |t| + S.total Q.M ≤ Q.T)
    (d : ℕ) (hε : 0 < ε) (p : Bool) :
    ∀ᶠ B in q.fan, ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ a in (stage q.main : Filter Stage), ∀ {P N : Legs},
      Fresh A e c a.2 P N → P.length+N.length ≤ d → ∀ v : ℝ × ℝ,
      |Lower.mean B (fun r => channel ν z (useStack p (addAt S e Γ t r)) e k v a P N) -
        channel ν z (useStack p S) e k (advance e α (time p t) v) a P N| ≤
          2 * Evolution.size v * (costAt Q A (k+k+2+d) * t^2 + ε) := by
  have hf := use_fits_at hs p
  obtain ⟨c,hd,hc⟩ := hf.room
  have he := Flow.advance_step_at (t := time p t) hf h hQ hr hc hd
    (by rwa [time_abs]) (by rwa [time_abs,use_total]) d hε
  have hsq : (time p t)^2 = t^2 := by rw [← sq_abs (time p t),time_abs,sq_abs]
  simp only [use_add_at, ← hsq]
  filter_upwards [eventually_curry_iff.mp he] with B hB
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hc.pos)] with c' hc'
  filter_upwards [hB] with a ha P N hP hn
  exact ha (hP.mono hc') hn

theorem evolve_at (hs : FitsAt Q A S) (h : SelectedAt ν X z μ Γ q) (hQ : Flow.Ready q Q)
    (hr : Flow.RatesAt q ν z Γ (unitReading μ) e k α γ)
    (d n : ℕ) (v : ℝ × ℝ) (hε : 0 < ε) (ht : Q.M * |t| ≤ 1/16)
    (hT : (n : ℝ) * (Q.M * |t|) + S.total Q.M ≤ Q.T) :
    ∃ D : Ensemble, ResultAt q.main Q A S D e k d v (fun p => (advance e α (time p t))^[n] v)
      (error n t v (costAt Q A (k+k+2+d) * t^2 + ε)) (n * (Q.M * |t|)) := by
  induction n generalizing S with
  | zero =>
    refine ⟨Cloud.pure S,?_⟩
    simpa only [Function.iterate_zero_apply,error,Nat.cast_zero,zero_mul] using start q.main hs e k d v
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hT
    have ht' : Q.M * |t| + S.total Q.M ≤ Q.T := by
      linarith only [hT,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (mul_nonneg Q.capacity.1.le (abs_nonneg t))]
    obtain ⟨B,hB,hf,he⟩ := ((q.tendsto_card.eventually (eventually_gt_atTop 0)).and
      ((q.fan_all (Flow.fits_add_at q hQ hs e ht ht')).and
        (eventually_all.mpr (extend hs h hQ hr ht ht' d hε)))).exists
    have hi (r) (hmem : r ∈ B) := ih (hf r hmem) (by
      rw [addAt,Stack.push_total,← add_assoc]
      exact hT)
    choose! D hD using hi
    refine ⟨average B D,average_of_average hB (fun r hmem => (hD r hmem).prob),?_,?_,?_⟩
    · intro W hW
      obtain ⟨r,hr',hw⟩ := average_mem hW
      exact (hD r hr').fit W hw
    · intro W hW
      obtain ⟨r,hr',hw⟩ := average_mem hW
      rw [(hD r hr').spent W hw,addAt,Stack.push_total,Nat.cast_succ,add_mul,one_mul,add_assoc]
    · intro p
      have hE := add_nonneg (mul_nonneg (cost_nonneg_at Q A (k+k+2+d)) (sq_nonneg t)) hε.le
      filter_upwards [he p,(eventually_all_finset B).mpr fun r hmem => (hD r hmem).bound p]
        with c hstep hall
      filter_upwards [hstep,(eventually_all_finset B).mpr hall] with a ha hi P N hp hn
      have hav := mean_bound (f := fun r => Coupled.value p (D r) ν z e k v a P N)
        (g := fun r => channel ν z (useStack p (addAt S e Γ t r)) e k
          ((advance e α (time p t))^[n] v) a P N)
        hB (fun r hmem => hi r hmem hp hn)
      rw [Coupled.value,sum_average,Function.iterate_succ_apply']
      have hstep' := error_succ hr.nonneg hr.upper e (time p t) v n hE
      simp only [error,time_abs] at hstep'
      exact (abs_sub_le _ _ _).trans ((add_le_add hav (ha hp hn _)).trans hstep')

end

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {q : Cycle}
  {Δ t ε α γ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {e : Bool} {k : ℕ}

theorem evolve (hs : Fits Q A S) (h : Selected ν X z μ Δ q)
    (hr : Flow.Rates q ν z Δ (unitReading μ) e k α γ)
    (d n : ℕ) (v : ℝ × ℝ) (hε : 0 < ε) (ht : Q.M * |t| ≤ 1/16)
    (hT : (n : ℝ) * (Q.M * |t|) + S.total Q.M ≤ Q.T) :
    ∃ D : Ensemble, Result q.main Q A S D e k d v (fun p => (advance e α (time p t))^[n] v)
      (error n t v (cost Q A (k+k+2+d) * t^2 + ε)) (n * (Q.M * |t|)) := by
  obtain ⟨D,hD⟩ := evolve_at hs.general h.general (Flow.ready_power q Q) hr.general d n v hε ht hT
  exact ⟨D,hD.original⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired
