module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Secant.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Signal

/-! Forward differences with a positive integer step allowed to grow
more slowly than the mesh denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Stress.Fixed Stress.Fixed.Construction
open Displacement (step)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

def secant (N m : ℕ → ℕ) (X : ℕ → Observable) (i : Fin 3) (n : ℕ) : Observable :=
  ((N n:ℝ)/m n) • (shift (m n • step i) (X n) - X n)

variable {X : Observable} {m : ℕ}

theorem shifted_support (hx : DependsOn X (box m : Set Site)) {v : Site} (hv : v ∈ box m) :
    DependsOn (shift v X) (box (m+m) : Set Site) := by
  intro σ τ he
  exact hx fun x hm => he _ (Displacement.add_mem hv hm)

theorem secant_support {N m : ℕ → ℕ} {X : ℕ → Observable} {n : ℕ}
    (hx : DependsOn (X n) (box (m n) : Set Site)) (i : Fin 3) :
    DependsOn (secant N m X i n) (box (m n + m n) : Set Site) := by
  have hv := shifted_support hx (Gap.Tower.Secant.step_box i (m n))
  have hw := dependsOn_box_mono (Nat.le_add_right (m n) (m n)) hx
  intro σ τ he
  simp only [secant,Pi.smul_apply,Pi.sub_apply,hv he,hw he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
