module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Visit
import Mathlib.Tactic

/-! Midpoint control on the complete series of paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

namespace Cone

theorem mul {f : (I → ℝ) → ℝ} (hf : Cone f) {a : ℝ} (ha : 0 ≤ a) :
    Cone (fun x => a * f x) :=
  ⟨continuous_const.mul hf.continuous,
    fun hx => mul_nonneg ha (hf.nonneg hx),
    fun hx hy => mul_le_mul_of_nonneg_left (hf.mono hx hy) ha,
    fun h => (hf.middle h).mul ha⟩

theorem sum {κ : Type} (s : Finset κ) {f : κ → (I → ℝ) → ℝ}
    (hf : ∀ k ∈ s, Cone (f k)) : Cone (fun x => ∑ k ∈ s, f k x) :=
  ⟨continuous_finsetSum _ fun k hk => (hf k hk).continuous,
    fun hx => Finset.sum_nonneg fun k hk => (hf k hk).nonneg hx,
    fun hx hy => Finset.sum_le_sum fun k hk => (hf k hk).mono hx hy,
    fun h => Triple.sum s fun k hk => (hf k hk).middle h⟩

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {f : I → (I → ℝ) → ℝ}

theorem walk (hA : ∀ i j, 0 ≤ A i j) (hf : ∀ i, Cone (f i)) (n : ℕ) (i : I) :
    Cone (Wick.walk A f n i) := by
  induction n generalizing i with
  | zero => exact (hf i).sweep i
  | succ n ih =>
    rw [Wick.walk]
    exact (sum _ (f := fun j x => A i j * Wick.walk A f n j x)
      (fun j _ => (ih j).mul (hA i j))).sweep i

theorem path (hA : ∀ i j, 0 ≤ A i j) (hf : ∀ i, Cone (f i)) (i : I) :
    Cone (Wick.path A f i) := by
  have hc (k) := (hf k).continuous
  have hh := Wick.summable_walk (J := A) hc i
  exact ⟨Wick.continuous_path hc i,
    fun hx => tsum_nonneg (fun n => (walk hA hf n i).nonneg hx),
    fun {x y} hx hy => (hh x).tsum_le_tsum (fun n => (walk hA hf n i).mono hx hy) (hh y),
    fun {x y z} h => Triple.tsum (hh x) (hh y) (hh z)
      (fun n => (walk hA hf n i).middle h)⟩

end Cone

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
