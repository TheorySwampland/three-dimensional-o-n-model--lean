module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Row

/-! At lag zero the moving mesh is exactly the rounded stationary exterior experiment, including its unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Critical Network
open Letter.Period.Magnetic.Short (locations snap region origin)
open Selection.Return.Local.Smooth (sites)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {m : ℕ}

def stencil (O : Flow.Family) : Seed.Stencil O.1 :=
  ⟨locations O,fun i => (O.2 i).pin.2.1,fun i => (O.2 i).pin.2.2⟩

theorem marks (hm : F.period = (width m:ℝ)) (j : ℕ) (k : Fin F.ends.count) :
    Lag.marks F 0 j k = (stencil (F.topWord k Flow.Frame.unit.2)).order m j := by
  rw [Lag.marks,Lag.mesh_zero,Seed.Stencil.order]
  let p := F.ends.outer k
  change List.ofFn (fun i : Fin p.size => (Collision.cell (Signal.step F j) (p.point i),
    ⌊F.ends.unit.val / (Signal.step F j).val⌋₊,p.color i)) =
      List.ofFn (fun i : Fin p.size => (sites (snap m j
        (fun k => 0 + (1:ℝ) • p.point k)) i,⌊(width m:ℝ)^j*(F.ends.unit.val*1)⌋₊,p.color i))
  apply congrArg List.ofFn
  funext i
  simp only [one_smul,zero_add,mul_one,Signal.step,hm,div_inv_eq_mul,mul_comm]
  refine Prod.ext ?_ rfl
  funext k
  simp only [Collision.cell,sites,snap,Selection.Return.Local.Smooth.Grid.snap,region,
    div_inv_eq_mul,mul_comm]

theorem injective {O : Flow.Family} (ho : Flow.Mark.Exterior O) :
    Function.Injective (origin (stencil O).x) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => ho.2.2 j hj,ho.2.1⟩

theorem volume (hm : F.period = (width m:ℝ)) (j : ℕ) :
    Lag.volume F 0 j = ((width m:ℝ)^(3:ℝ))^j := by
  rw [Lag.volume_zero,hm,← pow_mul,mul_comm j 3,pow_mul]
  exact congrArg (· ^ j) ((Real.rpow_natCast (width m:ℝ) 3).symm.trans (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
