module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Unit

/-! Vacuum preparation before taking charge components. The lattice
realization rule is shared by all local positive contractions and
uses just one label to certify the physical cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter Function
open Selection.Threshold (Fiber)
open Mixing (Order PositivePlane)
open Signed (Label Sector)
open Delete.Exterior (Motion System)
open ContinuousLinearMap (adjoint)

variable {ι Γ : Type*} [AddCommGroup Γ] {u : Ultrafilter ι} {N : ι → ℕ}
  {P : Fiber} [CompleteSpace P.E] {A : Frame P (u : Filter ι)}
  {G : Motion P} {Ω v : P.E} {χ ψ : P.Charge} {X : P.E →L[ℝ] P.E}
  {R : Requirement P (u : Filter ι) N} {hn : Tendsto N (u : Filter ι) atTop}
  {U : Set (P.E →L[ℝ] P.E)}

theorem relabel (h : Model.Column A G Ω χ R hn X) (ho : Order P ψ) :
    Model.Column A G Ω ψ R hn X := by
  filter_upwards [h] with j hj
  obtain ⟨t,hf,hv,hx,hr⟩ := hj
  let s : Disk.Lattice u N (Axial.width j) P ψ := { t with order := ho }
  exact ⟨s,hf,hv,hx,hr⟩

def OnDisk (P : Fiber) (U : Set (P.E →L[ℝ] P.E)) (X : P.E →L[ℝ] P.E) : Prop :=
  ‖X‖ ≤ 1 ∧ (∀ x ∈ P.positive, X x ∈ P.positive) ∧
    ∀ Y ∈ U, ∀ x, X (Y x) = Y (X x)

def core (G : Motion P) (Ω : P.E) (U : Set (P.E →L[ℝ] P.E)) : Set P.E :=
  {v | ∃ X, OnDisk P U X ∧
    G.H (adjoint X Ω) = G.terminal 1 v ∧ G.H (X Ω) = G.terminal 1 (G.J v)}

variable (H : Sector P Γ) (ha : PositivePlane A) (ho : ∀ k, Order P (H.charge k))

theorem onDisk (k : Label Γ) (hx : OnDisk P U X)
    (hs : ∀ Y ∈ U, ∀ a, (angle H ha ho).select a Y ∈ U) :
    OnDisk P U ((angle H ha ho).select k.val X) :=
  ⟨((angle H ha ho).norm_select _ X).trans hx.1,preserve H ha ho k X hx.2.1,
    (angle H ha ho).localize _ hs hx.2.2⟩

theorem prepare (he : ∀ k, H.adjoint k = H.charge (opposite k))
    (hc : ∀ k, G.Charge (H.charge k) (H.adjoint k))
    (hΩ : Ω ∈ P.magnetic) (hs : ∀ Y ∈ U, ∀ a, (angle H ha ho).select a Y ∈ U)
    (hr : ∀ X, OnDisk P U X → Model.Column A G Ω χ R hn X)
    (k : Label Γ) (hv : v ∈ core G Ω U) :
    Model.Admissible A G Ω (H.charge k) R hn v := by
  obtain ⟨X,hX,hx,hy⟩ := hv
  exact ⟨_,relabel (hr _ (onDisk H ha ho k hX hs)) (ho k),unit H ha ho he hc k hΩ hx hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
