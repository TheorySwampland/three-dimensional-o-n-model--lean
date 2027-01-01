module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Weight

/-! Separate each occupied activity into its reference-law part
and its zero-sum variation before making any products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Support (Space)
open Precision.Activity (size residue)
open UniqueCFT.Report (Law)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u v r q K : ℝ}
    (d : Entries A F v r) (p : Law A)

def reference (X : Finset Site) := Law.array (fun _ : ↥X => p)

theorem reference_single (x : Site) (a : ↥({x} : Finset Site) → A) :
    (reference p {x}).mass a = p.mass (a ⟨x,mem_singleton_self _⟩) := by
  change (∏ i, p.mass (a i)) = _
  rw [Fintype.prod_unique]
  rfl

def bare : Entries A F v r :=
  fun X a => (reference p X).mass a • ∑ i, d X i

def marked : Entries A F v r :=
  fun X => residue (reference p X) (d X)

theorem separate : d = marked d p + bare d p := by
  funext X c
  exact (sub_add_cancel _ _).symm

theorem bare_cost (X : Finset Site) : size (bare d p X) = ‖∑ i, d X i‖ := by
  simp only [size,bare,norm_smul,Real.norm_of_nonneg ((reference p X).positive _).le]
  rw [← sum_mul,Law.total,one_mul]

theorem marked_cell (x : Site) (a : A) :
    cell (marked d p) x a = residue p (cell d x) a := by
  unfold cell marked residue
  rw [reference_single,map_sub,map_smul]
  rw [← cell_sum]
  rfl

theorem bare_bound (hu : v ≤ u) (B : Bundle.Activity F u r)
    (ht : ∀ X, Bundle.extend F r hu X (∑ i, d X i) = Bundle.view F u r q X B)
    (hb : ‖B‖ ≤ K) (x : Site) :
    size (bare d p {x}) ≤ K := by
  rw [bare_cost,← extend_norm hu,ht,Bundle.view_singleton]
  exact (Bundle.singleton_norm _ _).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
