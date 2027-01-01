module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Keep

/-! The transfer to a smaller algebra is unique and linear.
It compares the same operation across all choices of intermediate
algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest

open UniqueCFT.Modular
open Cap.Row (self)
open scoped Topology Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}

variable {hi : D ≤ B}

theorem unique (h : ∀ Y ∈ D, ⟪x,Quarter.test r t Y (π/2)⟫_ℂ =
    ⟪z,Quarter.test r t Y (π/2)⟫_ℂ) : x = z := by
  have hg : Bridge r t (x-z) 0 := by
    intro Y hy
    rw [inner_sub_left,h Y hy,sub_self,inner_zero_left]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (hg.zero (x := x-z) (fun _ => inner_zero_left _)))

theorem Reads.unique {w : H} (h : Reads hi r t u v a z) (k : Reads hi r t u v a w) : z = w :=
  Nest.unique fun Y hY => (h Y hY).symm.trans (k Y hY)

def restrict (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) : H →L[ℂ] H :=
  let f (a : H) := (drop hi r t u v a).choose
  have h (a : H) : Reads hi r t u v a (f a) := (drop hi r t u v a).choose_spec.2
  let L : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun a b => (h _).unique (fun Y hy => by
        rw [inner_add_left,inner_add_left,h a Y hy,h b Y hy])
      map_smul' := fun c a => (h _).unique (fun Y hy => by
        rw [inner_smul_left,inner_smul_left,h a Y hy]; rfl) }
  L.mkContinuous 1 fun a => ((drop hi r t u v a).choose_spec.1).trans_eq (one_mul _).symm

theorem read (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (a : H) :
    Reads hi r t u v a (restrict hi r t u v a) :=
  (drop hi r t u v a).choose_spec.2

theorem contract (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (a : H) :
    ‖restrict hi r t u v a‖ ≤ ‖a‖ :=
  (drop hi r t u v a).choose_spec.1

theorem Bridge.transfer (h : Bridge u v a z) (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω) :
    Bridge r t (restrict hi r t u v a) z :=
  fun Y hY => ((read hi r t u v a) _ hY).symm.trans (h Y (hi hY))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest
end
