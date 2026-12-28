module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite

/-! Monomial arcs in a principalization chart. The coefficient at β in
column i includes the coordinate factor yᵢ. Thus a logarithmic derivative
along yᵢ = vᵢ t^(wᵢ) uses the weight wᵢ without a shift in β. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Finsupp

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mono (β : ι →₀ ℕ) (y : ι → ℝ) : ℝ := ∏ i, y i ^ β i

/-- The coefficient of degree k after contraction with t times the
velocity of the arc. Only positive integral weights are needed. -/
def arc (C : ι → (ι →₀ ℕ) → E) (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (v : ι → ℝ) (k : ℕ) : E :=
  ∑ β ∈ (finite_of_nat_weight_eq w (fun i => (hw i).ne') k).toFinset,
    mono β v • ∑ i, w i • C i β

/-- The two order tests use q = 0 for the table and q = 1 for drift. -/
def ArcOrder (α : ι →₀ ℕ) (q : ℕ) (C : ι → (ι →₀ ℕ) → E) : Prop :=
  ∀ w hw v, (∀ i, 0 < v i) → ∀ k < weight w α + q, arc C w hw v k = 0

private theorem separate {s : Finset (ι →₀ ℕ)} {c : (ι →₀ ℕ) → E}
    (h : ∀ v, (∀ i, 0 < v i) → ∑ β ∈ s, mono β v • c β = 0)
    {β : ι →₀ ℕ} (hβ : β ∈ s) : c β = 0 := by
  classical
  obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ (c β)
  have hp : (∑ b ∈ s, MvPolynomial.monomial b (L (c b))) = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite _)
    intro v hv
    have he := congrArg L (h v (fun i => hv i (Set.mem_univ i)))
    rw [map_sum, map_zero] at he ⊢
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) he
    rw [MvPolynomial.eval_monomial, prod_fintype _ _ (fun _ => pow_zero _),
      map_smul, smul_eq_mul, mul_comm, mono]
  have hc := congrArg (fun p : MvPolynomial ι ℝ => p.coeff β) hp
  simpa [MvPolynomial.coeff_sum, hβ, hL] using hc

variable {α β : ι →₀ ℕ} {C : ι → (ι →₀ ℕ) → E} {q : ℕ}

private theorem ArcOrder.weighted (h : ArcOrder α q C) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) (hlt : weight w β < weight w α + q) :
    ∑ i, w i • C i β = 0 := by
  apply separate (c := fun b => ∑ i, w i • C i b)
    (s := (finite_of_nat_weight_eq w (fun i => (hw i).ne') (weight w β)).toFinset)
    (fun v hv => h w hw v hv _ hlt)
  simp

private theorem weight_add [DecidableEq ι] (w : ι → ℕ) (i : ι) (n : ℕ) (β : ι →₀ ℕ) :
    weight (w + Pi.single i n) β = weight w β + β i * n := by
  rw [← smul_eq_mul, ← weight_single_index i n]
  simp only [weight_eq_sum, Pi.add_apply, smul_add, Finset.sum_add_distrib]

private theorem ArcOrder.isolate (h : ArcOrder α q C) (i : ι)
    (w : ι → ℕ) (hw : ∀ j, 0 < w j)
    (hlt : weight w β < weight w α + q)
    (hlt' : weight w β + β i < weight w α + α i + q) : C i β = 0 := by
  classical
  have hv : ∀ j, 0 < (w + Pi.single i 1 : ι → ℕ) j := fun j =>
    (hw j).trans_le (Nat.le_add_right _ _)
  have hs := h.weighted (β := β) hv (by simpa only [weight_add, mul_one] using hlt')
  rw [show (∑ j, (w + Pi.single i 1 : ι → ℕ) j • C j β) =
      (∑ j, w j • C j β) + C i β by
    simp [Pi.single_apply, add_smul, Finset.sum_add_distrib, ite_smul],
    h.weighted hw hlt, zero_add] at hs
  exact hs

/-- Missing even one factor can be detected by increasing just its
weight. The margin allows a second test with one chosen weight raised
by one, separating the columns even in the presence of cancellation. -/
theorem ArcOrder.zero_of_not_le (h : ArcOrder α q C) (i : ι)
    (hn : ¬ α ≤ β) : C i β = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, β j < α j := by
    by_contra! hle
    exact hn hle
  let n := β.degree + β i + 1
  let w := (fun _ : ι => 1) + Pi.single j n
  have hw : ∀ k, 0 < w k := fun k => Nat.add_pos_left zero_lt_one _
  have hgap : weight w β + β i < weight w α := by
    unfold w
    rw [weight_add, weight_add, ← degree_eq_weight_one]
    have he := Nat.mul_le_mul_right n hj
    rw [Nat.succ_mul] at he
    unfold n at *
    omega
  exact h.isolate i w hw (by omega) (by omega)

theorem ArcOrder.zero_at_leading (h : ArcOrder α 1 C) (i : ι) : C i α = 0 :=
  h.isolate i (fun _ => 1) (fun _ => zero_lt_one) (Nat.lt_succ_self _) (Nat.lt_succ_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
