module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Family
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

/-! The normalized layer estimate and the cost of replacing a single
vertical coupling by its linear part. Both estimates retain the
individual vacuum factors of the other layers. -/

public section
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return (Active)

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family

open NonGaussian
open Free (Dose Legs)

variable {K : Type} [Fintype K] {ν : State} {f : K → Dose} {a b : Site → ℝ}
    {u : K → ℝ} {U : ℝ} {S : Site → Site → Prop} {P N : Legs} {d : ℕ}

private theorem abs_mass_le_active (h : Family ν |f| a b u S) (hν : Active ν)
    (hf : Signed f) (s : Finset K) :
    Free.mass ν |total f s| ≤ Real.exp (4 * (∑ i ∈ s, u i) ^ 2) * vacuum ν f s := by
  rw [total_abs f s h.disjoint, ← vacuum_abs_active hν hf s]
  exact h.vacuum_le_active hν s

theorem read_le_active (h : Family ν |f| a b u S) (hν : Active ν)
    (hf : Signed f) (hU : ∑ i, u i ≤ U) (he : Chain.Allowed (total |f| Finset.univ) S P N)
    (hp : P.length ≤ d) (s : Finset K) :
    |read ν f s P N| ≤ Real.exp (4 * U ^ 2) * (d.factorial : ℝ) * Probe.load a b P N := by
  have hs := h.scale_sub_active hν s
  have hd := h.sep_sub s
  have ha := h.allowed_sub he s
  rw [← total_abs f s h.disjoint] at hs hd ha
  have hl := load_nonneg (fun i => (h.scale.ha i).le) (fun i => (h.scale.hb i).le) P N
  have hv := vacuum_pos ν f s
  obtain ⟨h₀, h₁⟩ := h.sum_bounds hU s
  have hm : Free.mass ν |total f s| ≤ Real.exp (4 * U ^ 2) * vacuum ν f s := by
    refine (h.abs_mass_le_active hν hf s).trans ?_
    gcongr
  rw [read, abs_div, abs_of_pos hv, div_le_iff₀ hv]
  exact (Thermal.Length.Return.Odd.Free.Scale.weighted hs hν hd ha).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hm (Nat.cast_le.mpr (Nat.factorial_le hp)) (Nat.cast_nonneg _)
      (mul_nonneg (Real.exp_pos _).le hv.le)) hl).trans_eq (by ac_rfl))

theorem step_active [DecidableEq K] (h : Family ν |f| a b u S) (hν : Active ν)
    (hf : Signed f) (hU : ∑ i, u i ≤ U) (he : Chain.Allowed (total |f| Finset.univ) S P N)
    (hp : P.length ≤ d) (hn : N.length ≤ d) {s : Finset K} {j : K} (hj : j ∉ s) :
    |read ν f (insert j s) P N - advance ν f s j P N| ≤
      charge d U * (u j)^2 * Probe.load a b P N := by
  have hs := h.schedule_active hν hj
  have ha := h.allowed_sub he (insert j s)
  rw [total_insert _ hj, add_comm] at ha
  rw [← total_abs f s h.disjoint, Pi.abs_apply] at hs ha
  have ht := Thermal.Length.Return.Odd.Free.Schedule.normalized hs hν (hf j) ha hp hn
  have hv := vacuum_pos ν f s
  have hl := load_nonneg (fun i => (h.scale.ha i).le) (fun i => (h.scale.hb i).le) P N
  obtain ⟨h₀, h₁⟩ := h.sum_bounds hU s
  have hu : u j ≤ U :=
    (Finset.single_le_sum (f := u) (fun i _ => (h.cost i).nonneg) (Finset.mem_univ j)).trans hU
  have hc := exp_loss_le d h₀ h₁ hu
  rw [read, advance, total_insert f hj, add_comm (f j), vacuum_insert ν f hj,
    div_mul_eq_div_div, ← sub_div, abs_div, abs_of_pos hv, div_le_iff₀ hv]
  refine ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.abs_mass_le_active hν hf s) (Chain.loss_nonneg d h₀ (u j))) hl).trans ?_)
  exact (le_of_eq (by ac_rfl)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hl) hv.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose Legs)

variable {K : Type} [Fintype K] {ν : State} {f : K → Dose} {a b : Site → ℝ}
    {u : K → ℝ} {U : ℝ} {P N : Legs} {d : ℕ}

theorem Interior.read_le_active (h : Interior ν |f| a b u) (hν : Active ν)
    (hf : Signed f) (hU : ∑ i, u i ≤ U) (he : Visible ν (Layer.total |f| Finset.univ) a b P N)
    (hp : P.length ≤ d) (s : Finset K) :
    |read ν f s P N| ≤ Real.exp (4 * U ^ 2) * (d.factorial : ℝ) *
      (growth U ^ (P.length + N.length) * Probe.load a b P N) := by
  have hr := (h.family_active hν hU).read_le_active hν hf hU (h.allowed he) hp s
  rwa [he.load] at hr

theorem Interior.step_active [DecidableEq K] (h : Interior ν |f| a b u)
    (hν : Active ν) (hf : Signed f) (hU : ∑ i, u i ≤ U)
    (he : Visible ν (Layer.total |f| Finset.univ) a b P N)
    (hp : P.length ≤ d) (hn : N.length ≤ d) {s : Finset K} {j : K} (hj : j ∉ s) :
    |read ν f (insert j s) P N - advance ν f s j P N| ≤
      charge d U * (u j)^2 * (growth U ^ (P.length + N.length) * Probe.load a b P N) := by
  have hr := (h.family_active hν hU).step_active hν hf hU (h.allowed he) hp hn hj
  rwa [he.load] at hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {a b : Site → ℝ} {P N : Legs} {d : ℕ}

theorem Ordered.read_le_active (h : Ordered ν |f| A B m T η) (hν : Active ν)
    (hf : Signed f) (he : Access ν |f| A B a b P N) (hp : P.length ≤ d) (hn : N.length ≤ d)
    (s : Finset K) :
    |read ν f s P N| ≤ ceiling d T * Probe.load a b P N := by
  have hr := (h.interior_active hν he.ha he.hb).read_le_active hν hf h.rate_le (h.visible he) hp s
  rw [he.load] at hr
  rw [ceiling, mul_assoc _ (growth _ ^ _)]
  exact hr.trans (mul_le_mul_of_nonneg_left (grow h he hp hn) (by positivity))

theorem Ordered.step_active (h : Ordered ν |f| A B m T η) (hν : Active ν)
    (hf : Signed f) (he : Access ν |f| A B a b P N) (hp : P.length ≤ d) (hn : N.length ≤ d)
    {s : Finset K} {j : K} (hj : j ∉ s) :
    |read ν f (insert j s) P N - advance ν f s j P N| ≤
      penalty d T * (m j)^2 * Probe.load a b P N := by
  have hr := (h.interior_active hν he.ha he.hb).step_active hν hf h.rate_le (h.visible he) hp hn hj
  rw [he.load] at hr
  refine hr.trans ((mul_le_mul_of_nonneg_left (grow h he hp hn)
    (mul_nonneg (charge_nonneg _ h.cap_nonneg) (sq_nonneg _))).trans_eq ?_)
  rw [penalty, rate, mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer

alias Ordered.read_le := Collision.Replica.Layer.Ordered.read_le_active
alias Ordered.step := Collision.Replica.Layer.Ordered.step_active

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer
