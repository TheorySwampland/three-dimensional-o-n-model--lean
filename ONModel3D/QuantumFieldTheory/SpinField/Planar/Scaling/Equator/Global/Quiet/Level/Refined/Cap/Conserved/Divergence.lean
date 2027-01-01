module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Saturation

/-! At the endpoint each column has zero divergence against every
exterior magnetic word, with the common radial normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open QFTInfra.CFT Stress.Insertion.Radial
open StressTensor.Unitarity (Angular)
open scoped RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s d : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

theorem null_column (q : Fin 3 → Primary G Δ d)
    (he : (angles hc hb d).L (q 0,q 1,q 2) = (-d) • (q 0,q 1,q 2)) (f : Raw) :
    (∑ i, ⟪(q i).val,K₀ G Δ i f⟫) = 0 := by
  obtain ⟨t,ht⟩ := exists_regular
  have hz : displacement ht.radius (q 0,q 1,q 2) = 0 := by
    have hu := displacement_norm hc hb ht (q 0,q 1,q 2)
    rw [he,Angular.pair_smul_right,neg_mul,add_neg_cancel,mul_zero] at hu
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu)
  have hx := congrArg (fun u => ⟪u,lift G Δ f⟫) hz
  have hd (i : Fin 3) : flow G Δ t (q i).val = t^d • (q i).val :=
    (q i).property.1 t ht.radius
  simp only [displacement,inner_add_left,inner_zero_left,raised_adjoint hc hb
    (transverse_bound hc hb) ht,hd,real_inner_smul_left,← mul_add] at hx
  rw [Fin.sum_univ_three]
  exact (mul_eq_zero.mp hx).resolve_left (Real.rpow_pos_of_pos ht.radius.1 _).ne'

variable {v : Primary G Δ (s+1)}
local notation "A" => angles hc hb (s+1)

theorem divergence (hs : (A).C v = (s*(s+1)) • v) (hz : (A).Z v = 0)
    (b : Fin 3) (f : Raw) :
    (∑ i, ⟪(panel A s v i b).val,K₀ G Δ i f⟫) = 0 :=
  null_column hc hb (fun i => panel A s v i b) (panel_eigen A hs hz b) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
