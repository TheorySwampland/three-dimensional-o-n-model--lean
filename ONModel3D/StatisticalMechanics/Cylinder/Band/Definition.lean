module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Density
import Mathlib.Tactic

/-! Even-step time differences and their equally spaced copies.
The high moment bound is the input to the frequency projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory Filter

variable {N L : ℕ+}

def spot (L : ℕ+) (j : ℕ) : Square L := Pi.single 0 (j : ZMod L.val)

def W (i : Fin N) (k : ℕ) (x : Square L) (s : Fin (2*k+1) → Layer N L) : ℝ :=
  ∑ j : Fin (k+1), ((-1 : ℝ)^(k-j.val) * k.choose j.val) *
    (s ⟨2*j.val,by omega⟩ x).val i

def batch (i : Fin N) (k d a : ℕ) (s : Fin (2*k+1) → Layer N L) :=
  ∏ j ∈ Finset.range (2*a), W i k (spot L (j*d)) s

def high (L : ℕ+) (β : ℝ) (i : Fin N) (k d a : ℕ) :=
  Increment.path (L := L) β (2*k) (batch i k d a)

def moment (L : ℕ+) (β : ℝ) (i : Fin N) (k d : ℕ) :=
  Increment.path (L := L) β (2*k) (fun s => W i k 0 s * W i k (spot L d) s)

def High (N : ℕ+) (β : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L in Shape.widths,
    ∀ d : ℕ, 0 < d → 32*d ≤ L.val → ∀ k : ℕ, 0 < k → C * k ≤ (d:ℝ) →
    ∃ a : ℕ, L.val ≤ 64*a*d ∧ 2*a*d < L.val ∧ ∀ i : Fin N,
      high L β i k d a ^ 2 ≤ Real.exp (ε * L.val) * (C * k / (d:ℝ))^(a*k)

theorem continuous_W (i : Fin N) (k : ℕ) (x : Square L) :
    Continuous (W i k x) := by
  unfold W
  fun_prop

theorem continuous_batch (L : ℕ+) (i : Fin N) (k d a : ℕ) :
    Continuous (batch (L := L) i k d a) :=
  continuous_finsetProd _ fun _ _ => continuous_W i k _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
