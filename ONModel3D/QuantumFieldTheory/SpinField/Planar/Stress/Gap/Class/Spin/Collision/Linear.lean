module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Diagonal

/-! Linearity of the first quotient slot, with all other labels fixed.
The linearity holds already on the lattice. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Construction Construction.ContactGrid
open QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {V : ι → PointSource n} {H : PointSource.Collection ι} {ρ : E → ι} {m : ℕ}

theorem origin_linear (h : PointSource.Joint ν V H) (hn : Tendsto n atTop atTop)
    (hρ : ∀ x, (V (ρ x)).X = (P.source x).X) (l : Fin m → ι)
    {y : Config 2 (m+1)} (hy : Function.Injective y) :
    IsLinearMap ℝ (fun x => H (m+1) (Fin.cons (ρ x) l) y) := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  let s := fun j => Stencil.site (mesh (n j)) ∘ y
  have ht (x : E) := h.tendsto (Fin.cons (ρ x) l) (x := s) hy (Compact.representatives ha y)
  constructor
  · intro x w
    refine tendsto_nhds_unique (ht (x+w)) (((ht x).add (ht w)).congr fun j => ?_)
    let q := fun i : Fin m => s j i.succ
    let f := fun i : Fin m => (V (l i)).X j
    have hg := Transfer.group_bounded (X := f) (fun i => (V (l i)).bounded j) q Finset.univ
    have hi (u : E) := ((((P.source u).bounded j).translate (s j 0)).mul hg).integrable ν
    simp only [PointSource.reading,Transfer.productWord,Fin.prod_univ_succ,
      Fin.cons_zero,Fin.cons_succ,hρ,P.add,Pi.add_apply,add_mul]
    exact (integral_add (hi x) (hi w)).symm
  intro a x
  refine tendsto_nhds_unique (ht (a • x)) (((ht x).const_mul a).congr fun j => ?_)
  simp only [PointSource.reading,Transfer.productWord,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,hρ,P.smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact (integral_const_mul _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
