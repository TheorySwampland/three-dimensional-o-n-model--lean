module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Past
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Reserve

/-! Compare the loss in a small panel with the ancestor's terminal
mass. Local estimates apply to the residual radii because the earlier
entrance kept the entire large panel unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open MeasureTheory NonGaussian Budget Height Bridge Filter
open Bridge.Prediction (region)
open Long.Margin (bulk)
open Long.Stage (expenseFactor expenseFactor_nonneg)
open scoped ENNReal

variable {I E Ω : Type} [MeasurableSpace Ω] {z w : Stage I E Ω}
    {q : I → ℝ} {x y : I} {d : ℕ}

def Clear (z : Stage I E Ω) (x : I) (d : ℕ) (q : I → ℝ) : Prop :=
  0 ≤ q ∧ q ≤ z.initial ∧
    ∀ b, z.loc b ∈ region (z.loc x) (2^d*2^z.s.v) → q b = z.initial b

theorem Earlier.clear (hw : w.Earlier z) (hK : 17 ≤ w.K)
    (hr : 2^d * 2^z.s.v ≤ (2:ℕ)^w.s.v)
    (he : tile w.s.v (w.loc x) = tile w.s.v (w.loc y))
    (hq : w.Fresh y q) : z.Clear x d q := by
  rw [Clear,hw.initial,hw.loc]
  refine ⟨hq.1,hq.2.1,fun b hb => hq.2.2 b ?_⟩
  exact Local.centered (K := w.K) (x := w.loc b) (y := w.loc y)
    (Relative.Probe.frame_outside _ _
      (Long.Stage.sub_region he (hr.trans (by omega)) hb)) (by norm_num; exact hK)

variable [Fintype I] [Fintype E] [DecidableEq I]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {c ρ γ C ε : ℝ}

def expense (z : Stage I E Ω) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ : ℝ) (x : I) := z.terminal x (z.panel x) (z.fine ν ρ x)

def Priced (z : Stage I E Ω) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ γ C : ℝ) (d : ℕ) : Prop :=
  ∀ x ∈ z.ends, ∀ q, z.Clear x d q → ∀ a,
    (∑ b ∈ z.panel x, Marked.total z.graph q a b (z.fine ν ρ x)) ≤
      ENNReal.ofReal (C*(2:ℝ)^(-γ*d)*bulk ν z.s.v) *
        ∑ b ∈ z.panel x, ENNReal.ofReal (response z.graph q a b)

def Recovered (z : Stage I E Ω) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ ε : ℝ) : Prop :=
  z.mix (z.lossRow ν ρ) ≤ ENNReal.ofReal (ε * bulk ν z.s.v) * z.incoming

theorem Valid.loss_eq (h : z.Valid) (hk : 17 ≤ z.K) :
    z.mix (z.lossRow ν ρ) = ∑ t : ↥z.tiles, z.expense ν ρ (z.pick t) :=
  Finset.sum_congr rfl fun _ _ =>
    (h.cut measurable_fine (fun _ hb => panel_hit hk hb)).symm

theorem Earlier.pay (hw : w.Earlier z) (hz : z.Priced ν ρ γ C d)
    (hk : 17 ≤ w.K) (hd : 2 ≤ d) (hr : 2^d * 2^z.s.v ≤ (2:ℕ)^w.s.v)
    (hx : x ∈ z.ends) (he : tile w.s.v (w.loc x) = tile w.s.v (w.loc y)) :
    z.expense ν ρ x ≤ ENNReal.ofReal (C*(2:ℝ)^(-γ*d)*bulk ν z.s.v) *
      w.terminal y (z.panel x) 1 := by
  have hu : 4*2^z.s.v ≤ (2:ℕ)^w.s.v :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd)).trans hr
  have ht : ∀ b ∈ z.panel x, w.hit y b :=
    fun _ hb => panel_hit hk (sub_panel hw.loc he hu hb)
  refine (hw.terminal_le he _ _).trans (hw.valid.compare measurable_fine ht ht _ ?_)
  intro q hq a
  rw [← hw.graph]
  exact hz x hx q (hw.clear hk hr he hq) a

theorem Earlier.group (hw : w.Earlier z) (hz : z.Priced ν ρ γ C d)
    (hk : 17 ≤ w.K) (hf : w.Full c) (hd : 2 ≤ d)
    (hr : 2^d * 2^z.s.v ≤ (2:ℕ)^w.s.v) (hc : 0 < c) (hy : y ∈ w.ends) :
    (∑ t ∈ z.descendants w y, z.expense ν ρ (z.pick t)) ≤
      ENNReal.ofReal (C*(2:ℝ)^(-γ*d)*bulk ν z.s.v) *
        ((box (17+1)).card * (ENNReal.ofReal (1/c) * w.terminal y (w.targets y) 1)) := by
  have hu : 4*2^z.s.v ≤ (2:ℕ)^w.s.v :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd)).trans hr
  refine (Finset.sum_le_sum fun t ht =>
    hw.pay hz hk hd hr (z.pick_mem t) (Finset.mem_filter.mp ht).2).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  let H := fun b => ∑' u, w.atWord y u * Marked.read w.graph w.initial w.start b 1 u
  exact (cover hw.loc hu y H).trans (mul_le_mul_right (hf.all_le hw.valid hk hc hy) _)

theorem Earlier.loss_price (hw : w.Earlier z) (hz : z.Priced ν ρ γ C d)
    (hk : 17 ≤ w.K) (hf : w.Full c) (hd : 2 ≤ d)
    (hr : 2^d * 2^z.s.v ≤ (2:ℕ)^w.s.v) (hc : 0 < c) :
    (∑ t : ↥z.tiles, z.expense ν ρ (z.pick t)) ≤
      (ENNReal.ofReal (C*(2:ℝ)^(-γ*d)*bulk ν z.s.v) *
        ((box (17+1)).card * ENNReal.ofReal (1/c))) * w.incoming := by
  rw [hw.partition,← hw.valid.mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  simpa only [mul_assoc] using hw.group hz hk hf hd hr hc (w.pick_mem t)

theorem Earlier.recover (hw : w.Earlier z) (hν : IsFreeBoundaryState betaChi ν)
    (hz : z.Priced ν ρ γ C d) (hv : z.Valid) (hk : 17 ≤ w.K) (hk' : 17 ≤ z.K)
    (hf : w.Full c) (hd : 2 ≤ d) (hr : 2^d*2^z.s.v ≤ (2:ℕ)^w.s.v)
    (hc : 0 < c) (hC : 0 < C)
    (hM : w.incoming ≤ ENNReal.ofReal ((2:ℝ)^(z.rate*d)) * z.incoming)
    (he : expenseFactor C c * (2:ℝ)^((z.rate-γ)*d) ≤ ε) :
    z.Recovered ν ρ ε := by
  have hp := hw.loss_price hz hk hf hd hr hc
  have hb := Long.Margin.bulk_pos hν z.s.v
  have heq :
      ENNReal.ofReal (C*(2:ℝ)^(-γ*d)*Long.Margin.bulk ν z.s.v) *
        ((box (17+1)).card * ENNReal.ofReal (1/c)) =
      ENNReal.ofReal (Long.Margin.bulk ν z.s.v) *
        ENNReal.ofReal (expenseFactor C c * (2:ℝ)^(-γ*d)) := by
    rw [← ENNReal.ofReal_mul hb.le,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),expenseFactor]
    congr 1
    ring
  rw [heq,mul_assoc] at hp
  rw [Recovered,hv.loss_eq hk',mul_comm ε,ENNReal.ofReal_mul hb.le,mul_assoc]
  refine hp.trans (mul_le_mul_right ?_ _)
  exact (Long.History.absorb_reserve (expenseFactor_nonneg hC hc) le_rfl hM).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal he) _)

variable {l : List Segment} {X : ℕ → ℝ} {η : ℝ} {k₀ k J N i m : ℕ}

def depths (m k₀ k : ℕ) : Finset ℕ := Finset.Icc (m * min k₀ k) (m * max k₀ k)

theorem recover (hν : IsFreeBoundaryState betaChi ν)
    (hL : Admissible X η k₀ k J N l) (h₀ : 0 < k₀) (hk : 0 < k)
    (hK : 17 ≤ z.K) (hr : 0 ≤ z.rate) (hc : 0 < c) (hC : 0 < C)
    (hi : i < l.length) (hm : m ≤ i)
    (hv : (z.atIndex l i hi).Valid)
    (hw : (z.atIndex l (i-m) (by omega)).Valid)
    (hf : (z.atIndex l (i-m) (by omega)).Full c)
    (hp : ∀ d ∈ depths m k₀ k, (z.atIndex l i hi).Priced ν ρ γ C d)
    (hs : ∀ d ∈ depths m k₀ k, 2 ≤ d ∧
      expenseFactor C c * (2:ℝ)^((z.rate-γ)*d) ≤ ε) :
    (z.atIndex l i hi).Recovered ν ρ ε := by
  obtain ⟨d,hd,hgap,hM⟩ := reserve_mass hL h₀ hk hr hi hm
  have he := earlier hL hr hi (show i-m < l.length by omega) (Nat.sub_le ..) hw
  exact he.recover hν (hp d hd) hv hK hK hf (hs d hd).1 hgap hc hC hM (hs d hd).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
