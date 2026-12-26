module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Tape
import Mathlib.Tactic

/-! Reading arbitrarily marked, disjoint time intervals as products of elementary transfer powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}

theorem trace_cells (A : Matrix X X ℝ) (a c n : Fin m → ℕ) (f : Fin m → X → ℝ)
    (hc : ∀ i, 0 < c i) (hn : ∀ i, a i + c i = n i)
    {l : ℕ} [NeZero l] (hl : ∑ i, n i = l) :
    (List.ofFn fun i => A ^ a i * Matrix.diagonal (f i) * A ^ c i).prod.trace =
      ∑ σ : Fin l → X, (∏ j, A (σ j) (σ (j+1))) *
        ∏ i, f i (σ (cyclic l ((∑ j ∈ Finset.Iio i, n j) + a i))) := by
  have he (i : Fin m) : c i - 1 + 1 = c i := Nat.sub_add_cancel (hc i)
  have h : ∑ i, (a i + (c i - 1 + 1)) = l := by simp only [he, hn, hl]
  simpa only [he, hn] using trace_tape A a (fun i => c i - 1) f h

variable [Fintype P] [DecidableEq P]

theorem sites (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ)
    (rev : Bool) (b : ZMod L.val) (s : Fin m → Site L) (a c n : Fin m → ℕ)
    (f : Fin m → Spin N → ℝ) (hc : ∀ i, 0 < c i) (hn : ∀ i, a i + c i = n i)
    (hlen : ∑ i, n i = L.val)
    (hpos : ∀ i, level rev (s i) = b + ↑((∑ j ∈ Finset.Iio i, n j) + a i)) :
    total β x w (fun σ => ∏ i, f i (σ (s i))) =
      (List.ofFn fun i => Q L β x w ^ a i * insert x (f i) (offset (s i) 0) *
        Q L β x w ^ c i).prod.trace := by
  let g := fun (i : Fin m) (z : Row P L) => f i (x (z (offset (s i) 0)))
  refine Eq.trans ?_ (trace_cells (Q L β x w) a c n g hc hn hlen).symm
  apply total_rows rev b
  intro σ
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [g, rows, chart_at rev b _ _ (hpos i), Function.comp_apply]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
