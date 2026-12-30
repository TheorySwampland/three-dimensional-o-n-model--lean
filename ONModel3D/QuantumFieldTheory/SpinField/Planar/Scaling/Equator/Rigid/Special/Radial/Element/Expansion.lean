module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Tracking
import Mathlib.Tactic.Ring

/-! The quadrature of the mesh matrix element uses reflected sites on the left
and translated sites on the right. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical MeasureTheory Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.Stiffness.Markov (mirror)
open Axis.Purity.Insert (Grid lift)
open Selection.Network.Mobius (Table)

variable {m n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)

def leftSite (t : ℕ → ℝ) (z : ℂ) (i : ℕ) (u : Site) : Site :=
  mirror 0 0 (step t (-z) i + u)

def rightSite (t : ℕ → ℝ) (z : ℂ) (a b : ℝ) (i : ℕ) (u : Site) : Site :=
  lift (depth t a i + depth t b i) + (step t (-z) i + u)

def edges (m n : ℕ) (t : ℕ → ℝ) (z : ℂ) (a b : ℝ) (i : ℕ) : Fin (m+n) → Site → Site :=
  Fin.append (fun _ : Fin m => leftSite t z i) (fun _ : Fin n => rightSite t z a b i)

def center (a : ℝ) := Grid.displaced g.cell (a • QFTInfra.CFT.axis 0) (fun i => lift (depth t a i))

def gridMoment (m n : ℕ) (l : Fin (m+n) → Fin 2) (Z : Table) (z : ℂ) (a b : ℝ) (i : ℕ)
    (x : Config 2 (m+n)) : ℝ :=
  weightedMoment ν (probeUnit ν g.F g.p (g.a i)).val l (sites (g.a i) (edges m n t z a b i) x)
    (g.read (center g a) (Table.place (a • QFTInfra.CFT.axis 0) Z) i)

theorem expansion (l : Fin m → Fin 2) (f : Fin m → RealTest) (k : Fin n → Fin 2)
    (q : Fin n → RealTest) (Z : Table) (z : ℂ) (a b : ℝ) {i : ℕ} (hi : (g.a i).val ≤ 1) :
    let D := fun x => Thermal.Reheat.Integral.tests (g.a i) (Fin.append f q) x *
      gridMoment g m n (Fin.append l k) Z z a b i x
    Integrable D ∧ meshIntegral g l f k q Z z a b i = ∫ x, D x := by
  let W := Table.place (a • QFTInfra.CFT.axis 0) Z
  have h := quadrature ν g.raw hi (probeUnit ν g.F g.p (g.a i)) (Fin.append l k) (Fin.append f q)
    (edges m n t z a b i) (g.bounded (center g a) W i)
  refine ⟨h.1, Eq.trans ?_ h.2⟩
  unfold meshIntegral
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : g.read (center g a) W i σ = g.read g.cell Z i (StatisticalMechanics.shift (lift (depth t a i)) σ) :=
    congrFun (g.displaced_read g.cell (a • QFTInfra.CFT.axis 0) (fun j => lift (depth t a j)) Z i) σ
  simp only [he, Fin.prod_univ_add (a := m) (b := n), edges, Fin.append_left, Fin.append_right]
  change input g l f i (bra t z i σ) *
    (g.read g.cell Z i (StatisticalMechanics.shift (lift (depth t a i)) σ) * input g k q i (ket t z a b i σ)) =
    (input g l f i (bra t z i σ) * input g k q i (ket t z a b i σ)) *
      g.read g.cell Z i (StatisticalMechanics.shift (lift (depth t a i)) σ)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
