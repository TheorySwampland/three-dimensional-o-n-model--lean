module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Converge


/-! Each strip has a fixed aperture and a fixed placement. Its
readings converge at every finite jet order without a uniformity
condition in the strip index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


open Filter

theorem test_limit {Ω : Type} [MeasurableSpace Ω]
    {x : ℕ → Values n (N Ω)} {y : Values n (N Ω)}
    (h : Tendsto x atTop (𝓝 y)) (t : Values n (Table.Map Ω)) (P : Dual ℝ (Jet ℂ n)) :
    Tendsto (fun m => P (read (x m) t)) atTop (𝓝 (P (read y t))) := by
  simp only [read_eq,map_sum,map_smul,smul_eq_mul]
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => ?_
  exact ((((N.eval Ω).flip (t j)).continuous.tendsto _).comp
    (tendsto_pi_nhds.mp h i)).mul_const _

variable {U : ℕ → Values n (A → Mass F q)} {W : Values n (A → Mass F q)}

theorem Margin.gap_limit (h : Margin F q v u s a) (hu : u < 1/2) (hs : s ≤ 1)
    (η : Wide) (hA : 1 ≤ F.protect) (V : Values n (Mass F q)) (d : Letter.Pattern A)
    (t : Values n (Table.Map (Flow.Slot.Local F u))) (P : Dual ℝ (Jet ℂ n))
    (ht : Tendsto U atTop (𝓝 W)) (i : Site) :
    Tendsto (fun m => h.gapRead hu hs η hA V (U m) d t P i) atTop
      (𝓝 (h.gapRead hu hs η hA V W d t P i)) := by
  let c (j : Fin d.1.card) := d.2 (d.1.equivFin.symm j)
  exact test_limit ((h.stripWindow hu hs d i).column_limit η hA
      (h.inner.trans (h.outer.trans hu)) V (U := fun m j => letter (U m) (c j))
      (W := fun j => letter W (c j))
      (fun j l => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht l) (c j))) t P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
