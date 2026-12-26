module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Insert
import Mathlib.Tactic

/-! Real continuous tests under the physical torus law, before and
after division by the periodic partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory PhaseDiagram FixedCenter
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {n m k : ℕ} {β : ℝ}

theorem integral_weight [NeZero n] (β : ℝ) (hm : 0 < m) (hk : 0 < k) (hn : n = m+k)
    {F : Layer N L × Layer N L → ℝ} (hF : Continuous F) :
    (∫ σ, F (read m σ) * torusWeight β (prismMap n L.val) σ ∂spinProduct N (T n L)) =
      ∫ x, ∫ y, F (x,y) * (Spectral.power N L β m (x,y)).re *
        (Spectral.power N L β k (x,y)).re ∂Vacuum.law N L ∂Vacuum.law N L := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he : n = l+j+2 := by omega
  subst he
  let g : C(Layer N L × Layer N L,ℂ) := ⟨fun z => F z,Complex.continuous_ofReal.comp hF⟩
  apply Complex.ofReal_injective
  simp_rw [← integral_complex_ofReal,Complex.ofReal_mul]
  refine (integral_insert β j l g).trans ?_
  refine integral_congr_ae <| ae_of_all _ fun x => integral_congr_ae <| ae_of_all _ fun y => ?_
  dsimp only
  rw [Stationary.power_real β _ x y,← Stationary.power_symm β (l+1) x y,
    Stationary.power_real]
  rfl

theorem partition_pos (N L : ℕ+) (hβ : 0 ≤ β) (hn : 2 ≤ n) :
    0 < Spectral.partition N L β n := by
  have : NeZero n := ⟨by omega⟩
  rw [partition N L hβ hn]
  exact torusPartition_pos _ _ _

theorem continuous_priorDensity (N L : ℕ+) (β : ℝ) (m k : ℕ) :
    Continuous (priorDensity (N := N) (L := L) β m k) :=
  ((Complex.continuous_re.comp (Spectral.power N L β m).continuous).mul
    (Complex.continuous_re.comp (Spectral.power N L β k).continuous)).div_const _

theorem priorDensity_pos (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k)
    (z : Layer N L × Layer N L) : 0 < priorDensity β m k z :=
  div_pos (mul_pos (Stationary.power_pos _ _ z.1 z.2) (Stationary.power_pos _ _ z.1 z.2))
    (partition_pos N L hβ (by omega))

theorem prior_test [NeZero n] (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k) (hn : n = m+k)
    {F : Layer N L × Layer N L → ℝ} (hF : Continuous F) :
    (∫ σ, F (read m σ) ∂law N L β n) =
      ∫ z, F z * priorDensity β m k z ∂(Vacuum.law N L).prod (Vacuum.law N L) := by
  have hi := (hF.mul (continuous_priorDensity N L β m k)).integrable_of_hasCompactSupport
    (μ := (Vacuum.law N L).prod (Vacuum.law N L)) (HasCompactSupport.of_compactSpace _)
  rw [law,integral_torusLaw,integral_weight β hm hk hn hF,
    ← partition N L hβ (by omega : 2 ≤ n), integral_prod (fun z => F z * priorDensity β m k z) hi]
  simp only [priorDensity,hn,← integral_div,← mul_div_assoc,mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
