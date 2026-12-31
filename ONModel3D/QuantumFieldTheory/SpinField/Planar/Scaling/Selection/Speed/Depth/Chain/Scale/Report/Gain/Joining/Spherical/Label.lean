module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Reading

/-! Point words and smooth window polynomials provide common radial labels independently of the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Multiple.Expansion.Window
open Uniqueness.Rank.Radial.Wall.Read (atom)
open Network.Flow (radial)
open Network.Flow.Cut (Label Combination evaluate evaluate_single label blank Covers)
open scoped Classical

def point (K : Kernel 2) (Δ : ℝ) (w : Label) : Hall K Δ :=
  Insertion.Radial.vector (magneticExtension K) Δ w.val

abbrev labels (K : Kernel 2) (Δ : ℝ) := evaluate (point K Δ)

theorem point_dense (K : Kernel 2) (Δ : ℝ) : DenseRange (labels K Δ) := by
  let V := LinearMap.range (labels K Δ)
  change Dense (V : Set (Hall K Δ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  apply Insertion.Radial.inner_vector_ext
  intro w
  rw [inner_zero_left]
  apply Submodule.inner_left_of_mem_orthogonal _ hx
  refine ⟨Finsupp.single (label w) 1,?_⟩
  rw [labels,evaluate_single,one_smul]
  rfl

theorem point_covers (K : Kernel 2) (Δ B : ℝ) :
    Covers (radial K Δ B) (labels K Δ) := by
  refine ⟨0,_,point_dense K Δ,?_⟩
  rintro _ ⟨p,rfl⟩
  exact ⟨p,by rw [pow_zero]; rfl⟩

abbrev Polynomial := Word →₀ ℝ

def tables (p : Polynomial) : Table p.support :=
  Table.ofWords (fun i => i.val) (fun i => p i.val)

theorem tables_valid (p : Polynomial) : (tables p).valid :=
  Table.ofWords_valid _ _

def smooth (K : Kernel 2) (Δ : ℝ) : Polynomial →ₗ[ℝ] Hall K Δ :=
  Finsupp.linearCombination ℝ (Word.vector (magneticExtension K) Δ)

theorem smooth_table (K : Kernel 2) (Δ : ℝ) (p : Polynomial) :
    smooth K Δ p = Table.vector (magneticExtension K) Δ (tables p) := by
  change (∑ w ∈ p.support, p w • w.vector (magneticExtension K) Δ) = _
  rw [← Finset.sum_attach p.support,← Finset.univ_eq_attach]
  rfl

theorem smooth_dense (hc : (magneticExtension K).IsConformal (fun _ => Δ)) :
    DenseRange (smooth K Δ) := by
  let V := LinearMap.range (smooth K Δ)
  change Dense (V : Set (Hall K Δ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  apply equal_of_reads hc
  intro w
  rw [inner_zero_left,Window.radial_eq hc (show (atom w).val.valid from w.valid)]
  apply Submodule.inner_left_of_mem_orthogonal _ hx
  refine ⟨Finsupp.single w 1,?_⟩
  rw [smooth,Finsupp.linearCombination_single,one_smul]
  rfl

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
