module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.Euler

/-! First choose the layers at the tip. Inside each of the resulting
stacks choose the layers at the origin. The same finite average is
used for the signed word and its positive comparison word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired

open Collision Filter
open Collision.Coupled (both pair useStack time)
open Return (Tail)
open Collision.Ring (Stack)
open Collision.Evolution (BudgetAt Budget Band Ensemble FitsAt Fits)
open scoped Topology

section

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {q : Cycle}
    {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack} {k d : ℕ} {v w : ℝ × ℝ}
    {V W : Bool → ℝ × ℝ} {E H L M C α γ β : ℝ}

theorem compose_at {U : Tail} {Y : Ensemble} {D : Stack → Ensemble}
    (hy : ResultAt U Q A S Y true k (2+d) w W H L)
    (hx : ∀ R ∈ Y.support, ResultAt U Q A R (D R) false 0 (k+k+2+d) v V E M)
    (hc : ∀ p, Evolution.size (V p) ≤ C) :
    JointAt U Q A S (Cloud.act D Y) k d v w V W (2*Evolution.size w*E + 2*C*|H|) where
  prob := hy.prob.act fun R hr => (hx R hr).prob
  fit R hr := by
    obtain ⟨R',hR',hR⟩ := Cloud.mem_act hr
    exact (hx R' hR').fit R hR
  bound p := by
    filter_upwards [hy.right (V p) p,(eventually_all_finset Y.support).mpr fun R hr =>
      (hx R hr).left w p] with a ha hb P N hp hn
    have h₁ := hy.prob.bound (f := fun R => both p (D R) ν z k v w a P N)
      (g := fun R => pair ν z (useStack p R) k (V p) w a P N)
      (fun R hR => hb R hR hp hn)
    have h₂ := ha hp hn
    rw [both,Cloud.sum_act]
    refine (abs_sub_le _ _ _).trans (add_le_add h₁ (h₂.trans ?_))
    exact (mul_le_mul_of_nonneg_left (le_abs_self H)
      (mul_nonneg zero_le_two (Evolution.size_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc p) zero_le_two) (abs_nonneg _))

theorem joint_euler_at (hs : FitsAt Q A S) (h : SelectedAt ν X z μ Γ q)
    (hQ : Flow.Ready q Q)
    (hx : Flow.RatesAt q ν z Γ (unitReading μ) false 0 α γ)
    (hy : Flow.RatesAt q ν z Γ (unitReading μ) true k α β) (d : ℕ) (v w : ℝ × ℝ) (T : ℝ)
    (ht : Q.M * |T| + Q.M * |T| + S.total Q.M ≤ Q.T) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ D : Ensemble, JointAt q.main Q A S D k d v w
      (fun p => Terminal.Matrix.euler 2 α (time p T) v n)
      (fun p => Terminal.Matrix.euler α 2 (time p (-T)) w n) (err n) := by
  obtain ⟨ex,hex,h₁⟩ := Paired.euler_at h hx Q hQ A (k+k+2+d) v T
  obtain ⟨ey,hey,h₂⟩ := Paired.euler_at h hy Q hQ A (2+d) w (-T)
  let C := Real.exp (2*|T|)*Evolution.size v
  refine ⟨fun n => 2*Evolution.size w*ex n + 2*C*|ey n|,?_,?_⟩
  · simpa only [abs_zero,mul_zero,add_zero] using
      (hex.const_mul (2*Evolution.size w)).add (hey.abs.const_mul (2*C))
  filter_upwards [h₁,h₂] with n hl hr
  have hm := mul_nonneg Q.capacity.1.le (abs_nonneg T)
  obtain ⟨Y,hY⟩ := hr S hs (by rw [abs_neg];linarith only [hm,ht])
  have he (R) (hR : R ∈ Y.support) := hl R (hY.fit R hR) (by
    rw [hY.spent R hR,abs_neg,← add_assoc]
    exact ht)
  choose! D hD using he
  exact ⟨Cloud.act D Y,compose_at hY hD (fun p => size_euler_le_at hx T v p n)⟩

end

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {q : Cycle}
    {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {k d : ℕ} {v w : ℝ × ℝ}
    {V W : Bool → ℝ × ℝ} {E H L M C α γ β : ℝ}

theorem compose {U : Tail} {Y : Ensemble} {D : Stack → Ensemble}
    (hy : Result U Q A S Y true k (2+d) w W H L)
    (hx : ∀ R ∈ Y.support, Result U Q A R (D R) false 0 (k+k+2+d) v V E M)
    (hc : ∀ p, Evolution.size (V p) ≤ C) :
    Joint U Q A S (Cloud.act D Y) k d v w V W (2*Evolution.size w*E + 2*C*|H|) :=
  (compose_at hy.general (fun R hr => (hx R hr).general) hc).original

theorem joint_euler (hs : Fits Q A S) (h : Selected ν X z μ Δ q)
    (hx : Flow.Rates q ν z Δ (unitReading μ) false 0 α γ)
    (hy : Flow.Rates q ν z Δ (unitReading μ) true k α β) (d : ℕ) (v w : ℝ × ℝ) (T : ℝ)
    (ht : Q.M * |T| + Q.M * |T| + S.total Q.M ≤ Q.T) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ D : Ensemble, Joint q.main Q A S D k d v w
      (fun p => Terminal.Matrix.euler 2 α (time p T) v n)
      (fun p => Terminal.Matrix.euler α 2 (time p (-T)) w n) (err n) := by
  obtain ⟨err,herr,he⟩ := joint_euler_at hs.general h.general (Flow.ready_power q Q)
    hx.general hy.general d v w T ht
  refine ⟨err,herr,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨D,hD⟩ := hn
  exact ⟨D,hD.original⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired
