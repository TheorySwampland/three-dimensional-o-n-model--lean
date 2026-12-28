module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Definition

/-! Loss control for a fixed finite range of retained lengths.
The number of preceding retained stages is chosen before seeing the
finite graph, the list of height tests or the particular stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open MeasureTheory NonGaussian Budget Height Bridge Filter
open Long.Stage (expenseFactor)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ γ C c ε r : ℝ} {k₀ k d : ℕ}

section
variable {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] [Fintype E] [DecidableEq I]
    {z : Stage I E Ω}

/-- An earlier cut can start the remaining path at any vertex. -/
def probe (z : Stage I E Ω) (P : Site → I) (x a : I) (q : I → ℝ) : Arrival where
  I := I
  E := E
  graph := z.graph
  loc := z.loc
  P := P
  o := z.loc x
  a := a
  q := q

theorem lossRow_eq (P : Site → I) (x : I) (e : z.Ticket x) (q : I → ℝ) :
    z.lossRow ν ρ x e q =
      (∫⁻ ω, z.prior x e ω ∂z.law) *
        (z.arrive P (z.loc x) x e q).loss ν ρ z.s.v := rfl

theorem priced_of_small (P : Site → I)
    (hp : ∀ x ∈ z.ends, ∀ q, z.Clear x d q → ∀ a,
      (z.probe P x a q).Small ν ρ z.s.v (C*(2:ℝ)^(-γ*d))) :
    z.Priced ν ρ γ C d := by
  intro x hx q hq a
  have hn : 0 ≤ ∑ b ∈ z.panel x, response z.graph q a b :=
    Finset.sum_nonneg fun b _ => response_nonneg ..
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..),
    ← ENNReal.ofReal_mul' hn]
  exact hp x hx q hq a
end

/-- The same finite set of possible comparison distances works
uniformly for arbitrary finite graph experiments. -/
theorem recovery (hν : IsFreeBoundaryState betaChi ν) (h₀ : 0 < k₀) (hk : 0 < k)
    (hr : 0 ≤ r) (hg : r < γ) (hc : 0 < c) (hC : 0 < C) (he : 0 < ε) (b : ℕ) :
    ∃ m : ℕ, (∀ d ∈ depths m k₀ k, b < d) ∧
    ∀ {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] [Fintype E] [DecidableEq I]
      (z : Stage I E Ω), z.rate = r → 17 ≤ z.K →
      ∀ {X : ℕ → ℝ} {η : ℝ} {J N : ℕ} {l : List Segment},
      Admissible X η k₀ k J N l → ∀ (i : ℕ) (hi : i < l.length), m ≤ i →
        (z.atIndex l i hi).Valid →
        (z.atIndex l (i-m) (by omega)).Valid →
        (z.atIndex l (i-m) (by omega)).Full c →
        (∀ d ∈ depths m k₀ k, (z.atIndex l i hi).Priced ν ρ γ C d) →
        (z.atIndex l i hi).Recovered ν ρ ε := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    ((eventually_gt_atTop b).and (Long.History.small_after_reserve hg (expenseFactor C c) he)))
  have hh (j) (hj : j ∈ depths m k₀ k) :=
    hm j ((Nat.le_mul_of_pos_right m (lt_min h₀ hk)).trans (Finset.mem_Icc.mp hj).1)
  refine ⟨m,fun d hd => (hh d hd).2.1,?_⟩
  intro I E Ω _ _ _ _ z hz hK X η J N l hL i hi hm' hv hw hf hp
  refine recover hν hL h₀ hk hK (hz.symm ▸ hr) hc hC hi hm' hv hw hf hp ?_
  intro d hd
  rw [hz]
  exact ⟨(hh d hd).1,(hh d hd).2.2.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
