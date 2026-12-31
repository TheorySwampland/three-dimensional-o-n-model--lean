module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Slab

/-! The incoming and outgoing complex currents on the shrinking
cylinder. Complex conjugation makes both functions linear in the
disk operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le)
open Axis.Purity.Insert (Grid Column)
open Cylinder (point)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (K : Column g) (V : Point 2 → Point 2) (s b : ℝ)

local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "H" => Hilbert hν (nested_le u hW) g.tends

def below (x : H) (A : H →L[ℂ] H) (τ : ℝ) (z : ℂ) (i : Fin 3) : ℂ :=
  ∑ j : Fin 3, V (point (s-τ) z) j •
    conj (Opening.element hW K i j (point (s-τ) z) τ (s-τ-b) (A Ω) x)

def above (w : H) (A : H →L[ℂ] H) (τ : ℝ) (z : ℂ) (i : Fin 3) : ℂ :=
  ∑ j : Fin 3, V (point (s+τ) z) j •
    conj (Opening.element hW K i j (point (s+τ) z) b τ Ω (A.adjoint w))

theorem below_add (x : H) (A B : H →L[ℂ] H) :
    below hW K V s b x (A+B) = below hW K V s b x A + below hW K V s b x B := by
  funext τ z i
  simp only [below,Opening.element,_root_.add_apply,map_add,inner_add_left,smul_add,
    Finset.sum_add_distrib,Pi.add_apply]

theorem above_add (w : H) (A B : H →L[ℂ] H) :
    above hW K V s b w (A+B) = above hW K V s b w A + above hW K V s b w B := by
  funext τ z i
  simp only [above,Opening.element,map_add,_root_.add_apply,inner_add_right,smul_add,
    Finset.sum_add_distrib,Pi.add_apply]

theorem below_smul (x : H) (a : ℂ) (A : H →L[ℂ] H) :
    below hW K V s b x (a • A) = a • below hW K V s b x A := by
  funext τ z i
  simp only [below,Opening.element,_root_.smul_apply,map_smul,inner_smul_left,
    map_mul,starRingEnd_self_apply,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ a _

theorem above_smul (w : H) (a : ℂ) (A : H →L[ℂ] H) :
    above hW K V s b w (a • A) = a • above hW K V s b w A := by
  funext τ z i
  simp only [above,Opening.element,map_smulₛₗ,_root_.smul_apply,
    RingHom.id_apply,inner_smul_right,map_mul,starRingEnd_self_apply,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ a _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
