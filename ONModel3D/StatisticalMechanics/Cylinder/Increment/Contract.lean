module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Snoc

/-! Summing the unused layers joins the two ends of the observed path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

variable {m n : ℕ}

def initial (h : m ≤ n) (s : Fin (n+1) → Layer N L) (i : Fin (m+1)) :=
  s (i.castLE (Nat.succ_le_succ h))

theorem continuous_initial (N L : ℕ+) (h : m ≤ n) :
    Continuous (initial (N := N) (L := L) h) :=
  continuous_pi fun _ => continuous_apply _

theorem initial_snoc (h : m ≤ n) (s : Fin (n+1) → Layer N L) (y : Layer N L) :
    initial (Nat.le.step h) (Fin.snoc s y) = initial h s := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ : Fin (n+2) => Layer N L) y s (i.castLE (Nat.succ_le_succ h))

theorem continuous_back (N L : ℕ+) (β : ℝ) (n k : ℕ) :
    Continuous fun s : Fin (n+1) → Layer N L => P N L β k (s (Fin.last n)) (s 0) :=
  (continuous_P N L β k).comp
    (f := fun s : Fin (n+1) → Layer N L => (s (Fin.last n), s 0))
    ((continuous_apply (Fin.last n)).prodMk (continuous_apply 0))

theorem bridge_snoc (β : ℝ) (h : m ≤ n) (hk : 0 < k)
    {F : (Fin (m+1) → Layer N L) → ℝ} (hF : Continuous F) :
    bridge β (n+1) k (F ∘ initial (Nat.le.step h)) =
      bridge β n (1+k) (F ∘ initial h) := by
  have hc := (hF.comp (continuous_initial N L (Nat.le.step h))).mul
    (continuous_back N L β (n+1) k)
  refine (path_snoc β hc).trans ?_
  unfold bridge
  apply congrArg (path β n)
  funext s
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [P_add β Nat.one_pos hk, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [initial_snoc, Fin.snoc_last, show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl,
    Fin.snoc_castSucc, mul_assoc, mul_comm (P _ _ _ k _ _)]

theorem bridge_contract (β : ℝ) (h : m ≤ n) (hk : 0 < k)
    {F : (Fin (m+1) → Layer N L) → ℝ} (hF : Continuous F) :
    bridge β n k (F ∘ initial h) = bridge β m (n-m+k) F := by
  induction n, h using Nat.le_induction generalizing k with
  | base =>
    rw [Nat.sub_self, zero_add]
    rfl
  | succ n h ih =>
    rw [bridge_snoc β h hk hF, ih (by omega : 0 < 1+k), show n-m+(1+k)=n+1-m+k by omega]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
