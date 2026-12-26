module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Chain
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Snoc
import Mathlib.Tactic

/-! The reference law has independent end layers. The two endpoint
transition kernels therefore compose with the same time parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

theorem integral_ends (β : ℝ) (hm : 0 < m) {f g : Layer N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ s, f (s 0) * g (s (Fin.last m)) ∂base N L β m) =
      (∫ x, f x ∂law N L β) * ∫ y, g y ∂law N L β := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hc : Continuous fun s : Path N L (k+1) => f (s 0) * g (s (Fin.last (k+1))) :=
    by fun_prop
  rw [FixedCenter.Large.Cylinder.integral_cons _ hc, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, integral_const_mul]
  have ht : Continuous (fun s : Path N L k => g (s (Fin.last k))) := hg.comp (continuous_apply _)
  rw [Increment.integral_snoc _ k ht]
  simp only [Fin.snoc_last, integral_const, probReal_univ, one_smul]

theorem integral_join (β : ℝ) (hm : 0 < m) (hu : 0 < u) (s : Path N L m) :
    (∫ t, join β u s t ∂base N L β m) = 1 := by
  have hc (x : Layer N L) : Continuous (P N L β u x) :=
    (continuous_P N L β u).comp (Continuous.prodMk_right x)
  unfold join
  rw [integral_ends β hm (hc _) (hc _), integral_P _ _ _ hu, integral_P _ _ _ hu, mul_one]

theorem join_add (β : ℝ) (hm : 0 < m) (hu : 0 < u) (hn : 0 < n) (s t : Path N L m) :
    join β (u+n) s t = ∫ z, join β u s z * join β n z t ∂base N L β m := by
  have hc (x y : Layer N L) : Continuous (fun z => P N L β u x z * P N L β n z y) :=
    ((continuous_P N L β u).comp (Continuous.prodMk_right x)).mul
      ((continuous_P N L β n).comp (Continuous.prodMk_left y))
  unfold join
  rw [P_add β hu hn, P_add β hu hn, ← integral_ends β hm (hc _ _) (hc _ _)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
