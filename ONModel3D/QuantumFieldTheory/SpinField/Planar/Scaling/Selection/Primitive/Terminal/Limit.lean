module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Slice
public import Mathlib.Analysis.Complex.Basic

/-! If the leading vector coefficients agree on every high-power
substitution, a coefficientwise limit of the second family agrees at
the first nonzero bidegree, ordered first by s and then by t. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries Filter
open scoped Topology

variable {ι : Type}

/-- Through the first nonzero coefficient all components agree.
This includes the case of identical vanishing. -/
def SameLeading (f g : ι → Series) : Prop :=
  ∀ d : ℕ, (∀ i, ∀ l < d, coeff l (f i) = 0) → ∀ i, coeff d (f i) = coeff d (g i)

variable {P L : ι → Plane} {H : ℕ → ι → Plane}

def Comparison (P : ι → Plane) (H : ℕ → ι → Plane) : Prop :=
  ∀ N c, SameLeading (fun i => diagonal N c (P i)) (fun i => diagonal N c (H N i))

def Converges (H : ℕ → ι → Plane) (L : ι → Plane) : Prop :=
  ∀ i j k, Tendsto (fun N => coeff k (coeff j (H N i))) atTop (𝓝 (coeff k (coeff j (L i))))

theorem Comparison.first (ha : Comparison P H) (ht : Converges H L)
    {j k : ℕ} (hj : ∀ i, ∀ l < j, coeff l (P i) = 0)
    (hk : ∀ i, ∀ d < k, coeff d (coeff j (P i)) = 0) (i : ι) :
    coeff k (coeff j (P i)) = coeff k (coeff j (L i)) := by
  apply tendsto_nhds_unique _ (ht i j k)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  apply extract (N := N)
  intro c
  exact ha N c _ (fun r _ hd => zero_before (hj r) (hk r) hN hd c) i

theorem Comparison.through (ha : Comparison P H) (ht : Converges H L) (n : ℕ) :
    (∀ i, ∀ j ≤ n, coeff j (P i) = 0) ↔ ∀ i, ∀ j ≤ n, coeff j (L i) = 0 := by
  constructor
  · intro hp i j hj
    apply PowerSeries.ext
    intro k
    rw [← ha.first ht (j := j) (k := k) (fun r l hl => hp r l (hl.le.trans hj))
      (fun r d _ => by rw [hp r j hj,map_zero]),hp i j hj]
  intro hl i j hj
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    have hp (r : ι) (l : ℕ) (hl : l < j) : coeff l (P r) = 0 :=
      ih l hl r (hl.le.trans hj)
    apply PowerSeries.ext
    intro k
    induction k using Nat.strong_induction_on generalizing i with
    | ind k hk =>
      have hz (r : ι) (l : ℕ) (hs : l < k) : coeff l (coeff j (P r)) = 0 :=
        (hk l hs r).trans (map_zero _)
      rw [ha.first ht hp hz,hl i j hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
