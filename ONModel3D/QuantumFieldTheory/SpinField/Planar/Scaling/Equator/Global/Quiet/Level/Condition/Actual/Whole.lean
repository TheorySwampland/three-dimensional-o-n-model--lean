module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding

/-! At fixed mesh, convergence on all digit cylinders determines
the weak limit of preparations in the whole time-zero space. The
finite comparison maps are contractions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open Filter MeasureTheory StatisticalMechanics
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open Equator.Loop.Time.Light
open NonGaussian (betaChi)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure Config} {i : ℕ} {w : ∀ p, Wave.Layer p}

theorem whole_test (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ p, ‖w p‖ = 1)
    (v : Lp ℂ 2 ν.toMeasure) (b : ℂ)
    (h : ∀ {s : Finset Bit} (x : Row s),
      Tendsto (fun p => ⟪Plane.sampleAtom p x,w p⟫) (mesh (pure i))
        (𝓝 (⟪(Plane.atom ν x).val,v⟫ / b))) (x : Plane.Whole ν) :
    Tendsto (fun p => ⟪Plane.restrict ν p x,w p⟫) (mesh (pure i)) (𝓝 (⟪x.val,v⟫ / b)) := by
  let T := fun p (x : Plane.Whole ν) => ⟪Plane.restrict ν p x,w p⟫
  let G := fun (x : Plane.Whole ν) => ⟪x.val,v⟫ / b
  let R : Submodule ℂ (Plane.Whole ν) :=
    { carrier := {x | Tendsto (fun p => T p x) (mesh (pure i)) (𝓝 (G x))}
      zero_mem' := by simp [T,G]
      add_mem' := by
        intro x y hx hy
        simpa only [Set.mem_ofPred_eq,T,G,map_add,Submodule.coe_add,inner_add_left,add_div] using
          (show Tendsto (fun p => T p x) (mesh (pure i)) (𝓝 (G x)) from hx).add
            (show Tendsto (fun p => T p y) (mesh (pure i)) (𝓝 (G y)) from hy)
      smul_mem' := by
        intro c x hx
        simpa only [Set.mem_ofPred_eq,T,G,map_smul,Submodule.coe_smul,inner_smul_left,
          mul_div_assoc] using (show Tendsto (fun p => T p x) (mesh (pure i)) (𝓝 (G x))
            from hx).const_mul (starRingEnd ℂ c) }
  have he : Equicontinuous T := by
    refine (LipschitzWith.uniformEquicontinuous _ 1 fun p => ?_).equicontinuous
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist ⟪Plane.restrict ν p x,w p⟫ ⟪Plane.restrict ν p y,w p⟫ ≤ _ * dist x y
    rw [dist_eq_norm,dist_eq_norm,← inner_sub_left,← map_sub]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hw,mul_one]
    exact ((Plane.restrict ν p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Plane.restrict_bound ν p) (norm_nonneg _))
  have hg : Continuous G := (continuous_subtypeVal.inner continuous_const).div_const _
  have hc : IsClosed (R : Set (Plane.Whole ν)) := he.isClosed_setOfPred_tendsto hg
  have hspan : (Submodule.span ℂ {y | ∃ (s : Finset Bit) (x : Row s), Plane.atom ν x = y}).topologicalClosure ≤ R := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
    rintro _ ⟨s,y,rfl⟩
    have ht : Tendsto (fun p => ⟪Plane.restrict ν p (Plane.atom ν y),w p⟫ -
        ⟪Plane.sampleAtom p y,w p⟫) (mesh (pure i)) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) (Plane.atom_limit hν (pure i) y)
      rw [← inner_sub_left]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hw,mul_one])
    have h' := ht.add (h y)
    simp only [sub_add_cancel,zero_add] at h'
    exact h'
  rw [Plane.atom_dense] at hspan
  exact hspan (Submodule.mem_top (x := x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
