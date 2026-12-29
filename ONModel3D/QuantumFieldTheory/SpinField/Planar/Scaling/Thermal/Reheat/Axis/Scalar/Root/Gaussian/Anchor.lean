module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Rule

/-! A second view of the same physical cell, at any fixed zoom.
The report pitch and the truncation are both selected on the
original mesh, including in the second reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter StatisticalMechanics.PhaseDiagram

variable {S : LatticeFamily} {K : Set (FieldLaw 2)} {η c C : ℝ} (d : Design)

def zoom (b : Length.Band) (a u : Spacing) (j : ℕ) : Table :=
  fun i t σ => (u.val^3)⁻¹ * d.step b a j i t σ

def Observations (S : LatticeFamily) (K : Set (FieldLaw 2))
    (F : ∀ Q, Q ∈ K → Entries) : Prop :=
  ∀ r : ℝ, ∀ hr : 0 < r, ∀ m : ℕ, ∀ᶠ j in atTop, ∀ Q hQ,
    ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
    let u := zoomMesh r hr ∘ a
    Realization S b u z Q → Fits b u z (fun k => d.zoom (b k) (a k) (u k) j) (F Q hQ) m

variable {F : ∀ Q, Q ∈ K → Entries}

theorem anchored_zoom (h : d.Observations S K F) (r : ℝ) (hr : 0 < r) :
    ∃ s : ℕ → ℕ, ∀ Q hQ, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
      let u := zoomMesh r hr ∘ a
      Realization S b u z Q → Anchored b u z (fun k => d.zoom (b k) (a k) (u k)) (F Q hQ) s := by
  choose s hs using fun m => eventually_atTop.mp (h r hr m)
  refine ⟨s,fun Q hQ b a z => ?_⟩
  dsimp only
  exact fun hx m j hj => hs m j hj Q hQ b a z hx

theorem anchored (h : d.Observations S K F) :
    ∃ s : ℕ → ℕ, ∀ Q hQ, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
      Realization S b a z Q → Anchored b a z (fun k => d.column (b k) (a k)) (F Q hQ) s := by
  obtain ⟨s,hs⟩ := d.anchored_zoom h 1 one_pos
  refine ⟨s,fun Q hQ b a z hx => ?_⟩
  have he : zoomMesh 1 one_pos ∘ a = a := funext fun k => Subtype.ext
    (by simp [zoomMesh,Dilation.mesh])
  have ht := hs Q hQ b a z
  dsimp only at ht
  rw [he] at ht
  exact ht hx

theorem common {D : ℝ} (f : Rule S K D) (h : d.Observations S K f.tensor)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hK : K ⊆ family S) : f.Common := by
  intro Q hQ r hr hR hp
  obtain ⟨b,a,z,hx⟩ := hK hQ
  have hy : Realization S b (zoomMesh r hr ∘ a) (fun k => zoomUnit (z k) hp)
      (action (Real.log r) Q) := by
    rw [action,flow,Real.exp_log hr]
    exact hx.dilate hS hg hη hc hr hp
  obtain ⟨_,hu⟩ := d.anchored h
  obtain ⟨_,hv⟩ := d.anchored_zoom h r hr
  obtain ⟨j,hj,hj'⟩ := (hu Q hQ b a z hx).joint hx.fine (hv _ hR b a _ hy)
  exact ⟨b,a,z,fun k => d.step (b k) (a k) (j k),hx,hj,hj'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
