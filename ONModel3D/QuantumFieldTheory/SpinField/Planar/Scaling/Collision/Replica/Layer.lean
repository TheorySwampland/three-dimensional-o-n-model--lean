module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Gauge

/-! Uniform one-ring replacement with all remaining exponentials still
present. Bounds may depend on the fixed total dose and the number of
external legs, independently of the number of rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose Legs)

def ceiling (d : ℕ) (T : ℝ) :=
  Real.exp (4 * cap T ^ 2) * (d.factorial : ℝ) * growth (cap T) ^ (d+d)

def penalty (d : ℕ) (T : ℝ) :=
  charge d (cap T) * (Real.exp (8*T)^2)^2 * growth (cap T) ^ (d+d)

theorem ceiling_nonneg (d : ℕ) (T : ℝ) : 0 ≤ ceiling d T := by
  rw [ceiling, pow_add]
  exact mul_nonneg (by positivity) (mul_self_nonneg _)

theorem penalty_nonneg (d : ℕ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ penalty d T := by
  have hc : 0 ≤ cap T := mul_nonneg (sq_nonneg _) hT
  exact mul_nonneg (mul_nonneg (charge_nonneg d hc) (sq_nonneg _))
    (pow_nonneg (growth_pos hc).le _)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {a b : Site → ℝ} {P N : Legs} {d : ℕ}

private theorem grow (h : Ordered ν |f| A B m T η) (he : Access ν |f| A B a b P N)
    (hp : P.length ≤ d) (hn : N.length ≤ d) :
    growth (cap T) ^ (P.length + N.length) * Probe.load a b P N ≤
      growth (cap T) ^ (d+d) * Probe.load a b P N :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (growth_one_le h.cap_nonneg) (Nat.add_le_add hp hn))
    (load_nonneg (fun i => (he.ha i).le) (fun i => (he.hb i).le) P N)

theorem Ordered.read_le (h : Ordered ν |f| A B m T η) (hν : IsFreeBoundaryState betaChi ν)
    (hf : Signed f) (he : Access ν |f| A B a b P N) (hp : P.length ≤ d) (hn : N.length ≤ d)
    (s : Finset K) :
    |read ν f s P N| ≤ ceiling d T * Probe.load a b P N := by
  have hr := (h.interior hν he.ha he.hb).read_le hν hf h.rate_le (h.visible he) hp s
  rw [he.load] at hr
  rw [ceiling, mul_assoc _ (growth _ ^ _)]
  exact hr.trans (mul_le_mul_of_nonneg_left (grow h he hp hn) (by positivity))

theorem Ordered.step (h : Ordered ν |f| A B m T η) (hν : IsFreeBoundaryState betaChi ν)
    (hf : Signed f) (he : Access ν |f| A B a b P N) (hp : P.length ≤ d) (hn : N.length ≤ d)
    {s : Finset K} {j : K} (hj : j ∉ s) :
    |read ν f (insert j s) P N - advance ν f s j P N| ≤
      penalty d T * (m j)^2 * Probe.load a b P N := by
  have hr := (h.interior hν he.ha he.hb).step hν hf h.rate_le (h.visible he) hp hn hj
  rw [he.load] at hr
  refine hr.trans ((mul_le_mul_of_nonneg_left (grow h he hp hn)
    (mul_nonneg (charge_nonneg _ h.cap_nonneg) (sq_nonneg _))).trans_eq ?_)
  rw [penalty, rate, mul_pow]
  ring

omit [Fintype K] [LinearOrder K] in
theorem advance_eq (ν : State) (f : K → Dose) (s : Finset K) (j : K) (P N : Legs) :
    advance ν f s j P N = read ν f s P N +
      ∑ i ∈ (f j).support, f j i * ∑ l : Bool, read ν f s ((l,i)::P) ((!l,i)::N) := by
  simp only [advance, Free.linear, read, add_div, Finset.sum_div, mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
end
