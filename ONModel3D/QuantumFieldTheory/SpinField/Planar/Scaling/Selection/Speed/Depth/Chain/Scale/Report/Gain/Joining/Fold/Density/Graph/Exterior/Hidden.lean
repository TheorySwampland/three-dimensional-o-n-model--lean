module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Channel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the surviving unobserved states against an arbitrary bounded exterior row. A single step of the resulting state removes the entire sequence of delayed coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network
open Flow.Channel (rest coefficient)
open scoped InnerProductSpace Classical _root_.Ring Topology

variable {H K E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K}
    {D : K →L[ℝ] K} {e : E →L[ℝ] H} {q : ℝ}
    {Y : ℤ → K →L[ℝ] ℝ} {U : ℤ → H →L[ℝ] ℝ} {k : ℕ}

local notation "R₀" => rest t f g D

def history (t : H →L[ℝ] H) (f : K →L[ℝ] H) (g : H →L[ℝ] K) (D : K →L[ℝ] K)
    (k : ℕ) (Y : ℤ → K →L[ℝ] ℝ) (n : ℤ) (j : ℕ) : H →L[ℝ] ℝ :=
  (Y (n+((k*j:ℕ):ℤ))).comp (g.comp (rest t f g D ^ j))

theorem hidden (h : Flow.Channel t f g D e q) (k : ℕ)
    (hb : ∃ C, ∀ n, ‖Y n‖ ≤ C) :
    ∃ U : ℤ → H →L[ℝ] ℝ, (∃ M, ∀ n, ‖U n‖ ≤ M) ∧
      ∀ n, HasSum (history t f g D k Y n) (U n) := by
  obtain ⟨C,hC⟩ := hb
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let b (j : ℕ) := C * (‖g‖ * (q^j * ‖(1 : H →L[ℝ] H)‖))
  have hs : Summable b := (((summable_geometric_of_lt_one h.nonneg h.small).mul_right
    ‖(1 : H →L[ℝ] H)‖).mul_left ‖g‖).mul_left C
  have he (n : ℤ) (j : ℕ) : ‖history t f g D k Y n j‖ ≤ b j := by
    refine (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul (hC _) ?_ (norm_nonneg _) hc)
    exact (g.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (h.power_bound _) (norm_nonneg _))
  have hm (n : ℤ) : Summable (history t f g D k Y n) :=
    Summable.of_norm_bounded hs (he n)
  exact ⟨fun n => ∑' j, history t f g D k Y n j,⟨∑' j, b j,
    fun n => (hm n).hasSum.norm_le_of_bounded hs.hasSum (he n)⟩,fun n => (hm n).hasSum⟩

variable (hu : ∀ n, HasSum (history t f g D k Y n) (U n))

include hu in
theorem unfold_history (n : ℤ) :
    U n = (Y n).comp g + (U (n+k)).comp R₀ := by
  let L := (ContinuousLinearMap.compL ℝ H H ℝ).flip R₀
  have hs : HasSum (fun j => history t f g D k Y n (j+1)) ((U (n+k)).comp R₀) := by
    refine (L.hasSum (hu (n+k))).congr_fun fun j => ?_
    rw [history,history,pow_succ,show n+(↑(k*(j+1)):ℤ) = n+k+↑(k*j) by push_cast; ring]
    rfl
  have hh := ((hasSum_nat_add_iff' 1).mpr (hu n)).unique hs
  rw [Finset.sum_range_one,history,mul_zero,Nat.cast_zero,add_zero,pow_zero] at hh
  exact (sub_eq_iff_eq_add'.mp hh)

include hu in
theorem read_history (n : ℤ) :
    HasSum (fun j : ℕ => (Y (n+((k*(j+1):ℕ):ℤ))).comp (coefficient t f g D j))
      ((U (n+k)).comp (t.comp (f.comp D))) := by
  let L := (ContinuousLinearMap.compL ℝ K H ℝ).flip (t.comp (f.comp D))
  refine (L.hasSum (hu (n+k))).congr_fun fun j => ?_
  rw [history,show n+(↑(k*(j+1)):ℤ) = n+k+↑(k*j) by push_cast; ring]
  rfl

include hu in
theorem test_history (e : E →L[ℝ] H) (n : ℤ) :
    HasSum (fun j : ℕ => (Y (n+((k*j:ℕ):ℤ))).comp (g.comp ((R₀^j).comp e)))
      ((U n).comp e) :=
  ((ContinuousLinearMap.compL ℝ E H ℝ).flip e).hasSum (hu n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
