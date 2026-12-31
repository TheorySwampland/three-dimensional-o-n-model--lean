module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Chain
import ONModel3D.StatisticalMechanics.Cylinder.Increment.Snoc
import Mathlib.Tactic

/-! The law of the first part of a periodic path. Removing the unobserved
layers changes only the kernel joining the two retained endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter
open FixedCenter.Large.Cylinder
open scoped Topology

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
  {μ : Measure Y} [IsProbabilityMeasure μ] {K : C(Y × Y, ℝ)} {m n : ℕ}

def part (h : m ≤ n) (s : Fin n → Y) (i : Fin m) := s (i.castLE h)

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [T2Space Y] in
theorem continuous_part (h : m ≤ n) : Continuous (part (Y := Y) h) :=
  continuous_pi fun _ => continuous_apply _

def segment (μ : Measure Y) (K : C(Y × Y, ℝ)) (m : ℕ) (R : C(Y × Y, ℝ))
    (F : (Fin (m+1) → Y) → ℝ) :=
  ∫ s, F s * path K s * R (s 0, s (Fin.last m)) ∂Measure.pi (fun _ => μ)

private theorem remove (hK : Hermitian K) (h : m ≤ n)
    {F : (Fin (m+1) → Y) → ℝ} (hF : Continuous F) (R : C(Y × Y, ℝ)) :
    segment μ K (n+1) R (F ∘ part (Nat.succ_le_succ (Nat.le.step h))) =
      segment μ K n (comp μ R K) (F ∘ part (Nat.succ_le_succ h)) := by
  have hc := ((hF.comp (continuous_part (Nat.succ_le_succ (Nat.le.step h)))).mul
    (continuous_path K)).mul (R.continuous.comp
      ((continuous_apply 0).prodMk (continuous_apply (Fin.last (n+1)))))
  refine (Increment.integral_snoc μ _ hc).trans ?_
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only [Function.comp_apply]
  rw [comp_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have ei : part (Nat.succ_le_succ (Nat.le.step h)) (Fin.snoc s y) =
      part (Nat.succ_le_succ h) s := by
    funext i
    exact Fin.snoc_castSucc (α := fun _ : Fin (n+2) => Y) y s (i.castLE (Nat.succ_le_succ h))
  have ep : path K (Fin.snoc s y : Fin (n+2) → Y) = path K s * K (s (Fin.last n),y) := by
    unfold path
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.succ_last, Fin.succ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
  have ek : K (s (Fin.last n),y) = K (y,s (Fin.last n)) := hK _ _
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [ei, ep, ek, Fin.snoc_last, show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl,
    Fin.snoc_castSucc]
  ring

private theorem contract (hK : Hermitian K) (h : m ≤ n)
    {F : (Fin (m+1) → Y) → ℝ} (hF : Continuous F) (k : ℕ) :
    segment μ K n (power μ K k) (F ∘ part (Nat.succ_le_succ h)) =
      segment μ K m (power μ K (k+(n-m))) F := by
  induction n, h using Nat.le_induction generalizing k with
  | base =>
    rw [Nat.sub_self, add_zero]
    rfl
  | succ n h ih =>
    rw [remove hK h hF, show comp μ (power μ K k) K = power μ K (k+1) from
      comp_power μ K k 0, ih, show k+1+(n-m) = k+(n+1-m) by omega]

theorem ring_segment (hK : Hermitian K) (h : m ≤ n)
    {F : (Fin (m+1) → Y) → ℝ} (hF : Continuous F) :
    (∫ s : Fin (n+1) → Y, F (part (Nat.succ_le_succ h) s) * ∏ i, K (s i, s (i+1))
      ∂Measure.pi (fun _ => μ)) = segment μ K m (power μ K (n-m)) F := by
  have he (s : Fin (n+1) → Y) :
      ∏ i, K (s i, s (i+1)) = path K s * K (s 0, s (Fin.last _)) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [Fin.coeSucc_eq_succ]
    · rw [Fin.last_add_one]
      exact hK _ _
  have ht := contract (μ := μ) hK h hF 0
  rw [zero_add] at ht
  simp only [he, ← mul_assoc]
  exact ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
