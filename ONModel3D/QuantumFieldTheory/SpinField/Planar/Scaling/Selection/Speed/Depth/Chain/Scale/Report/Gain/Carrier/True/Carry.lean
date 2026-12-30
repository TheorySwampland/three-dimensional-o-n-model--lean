module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Project
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Corner combinations at different cells are translates of each other,
because one sensor is repeated over all cells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root
open Block (region index)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {L : ℕ} {P : Sensor A 0 L}

theorem center_add (L : ℕ) (v i : Site) : Block.center 0 L v + Block.center 0 L i = Block.center 0 L (v+i) := by
  simp only [Block.center,zero_add,smul_add]

theorem repeated_read (h : Repeated L P.read) (v i : Site) (σ : Ω) :
    P.read (StatisticalMechanics.shift (Block.center 0 L v) σ) i = P.read σ (v+i) := by
  rw [h _ i,h σ (v+i),Stiffness.Stem.shift_shift,center_add]

theorem region_move (L : ℕ) (v : Site) (T : Finset Site) :
    move (Block.center 0 L v) (region 0 L T) = region 0 L (move v T) := by
  ext x
  rw [Block.mem_region]
  have hi (z : Site) (j : Fin 3) : index 0 L z j = (z j + L)/(2*L+1) := by
    simp [Block.index,Block.width]
  have hc (j : Fin 3) : Block.center 0 L v j = (2*L+1)*v j := by simp [Block.center,Block.width]
  have h (z : Site) : index 0 L (Block.center 0 L v + z) = v + index 0 L z := by
    funext j
    rw [Pi.add_apply,hi,hi,Pi.add_apply,hc,show (2*(L:ℤ)+1)*v j + z j + L =
      z j + L + (2*L+1)*v j by ring,Int.add_mul_ediv_left _ _ (by positivity),add_comm]
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    change index 0 L (Block.center 0 L v + z) ∈ move v T
    rw [h]
    exact (mem_move v _).mpr (Block.mem_region.mp hz)
  · intro hx
    have h₁ : x = Block.center 0 L v + (x - Block.center 0 L v) := (add_sub_cancel _ _).symm
    rw [h₁,h] at hx
    rw [h₁]
    exact (mem_move _ _).mpr (Block.mem_region.mpr ((mem_move v _).mp hx))

theorem load_carry (h : Repeated L P.read) (x : Site → A) (v : Site) (T : Finset Site) (σ : Ω) :
    load P (Reference.shift v x) T (StatisticalMechanics.shift (Block.center 0 L v) σ) =
      load P x (move v T) σ := by
  let c := Block.center 0 L v
  have hch (τ : Ω) : chance P (Reference.shift v x) T (StatisticalMechanics.shift c τ) =
      chance P x (move v T) τ := by
    rw [chance,chance,move,prod_map]
    refine prod_congr rfl fun i _ => ?_
    rw [repeated_read h]
    rfl
  refine congrArg Real.log ?_
  rw [← region_move,total,total,← integral_movePattern (N := 2) c (region 0 L T)]
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only
  rw [weight_move,← hch,shift_fill]

theorem move_cells (v a b : Site) : move v (cells a b) = cells (v+a) (v+b) := by
  ext x
  have hx : x = v + (x-v) := (add_sub_cancel _ _).symm
  rw [hx,mem_move,mem_cells,mem_cells]
  refine forall_congr' fun j => ?_
  simp only [Pi.add_apply,Pi.sub_apply]
  omega

/-- The corner combination of the cell v is the one of the origin moved by v. -/
theorem cut_carry (h : Repeated L P.read) (v b : Site) :
    (fun x => cut P x v (v+b)) = carry L v fun x => cut P x 0 b := by
  funext x σ
  unfold cut corners carry
  refine sum_congr rfl fun g _ => congrArg (sign g * ·) ?_
  dsimp only
  rw [load_carry h,move_cells,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
