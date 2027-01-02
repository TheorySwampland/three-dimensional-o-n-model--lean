module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Interval

/-! The cover is indexed by the actual ancestor names. An arbitrary number of sites may have the same ancestor, or may even be charged to the same original site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Set Metric
open scoped Classical
open Shield.Frontier.Letter.Physical.Ancestor (names)
open Shield.Lattice (size size_pos point point_eq centerAt locate)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
variable {m ℓ N i h j : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {b c C D r : ℝ} {z : Space} {o : Shield.Lattice.Space}
set_option maxHeartbeats 900000

variable {ι : Type} {p : ι → Space} {a : ι → ℝ}

def Charges (A : Finset L.Index) (ℓ N : ℕ) (p : ι → Space) (a : ι → ℝ)
    (z : Space) (o : Shield.Lattice.Space) (b c C : ℝ) :=
  ∀ i, ∃ x ∈ A, dist (p i) (placed z o b (point L ℓ N x)) ≤ (C-1)*(b*size m ℓ N (L.level x)) ∧
    c * (b*size m ℓ N (L.level x)) ≤ a i

theorem Charges.positive (g : Charges A ℓ N p a z o b c C) (hb : 0 < b) (hc : 0 < c)
    (i : ι) : 0 < a i := by
  obtain ⟨x,_,_,ha⟩ := g i
  exact (mul_pos hc (mul_pos hb (size_pos ..))).trans_le ha

theorem Charges.cover (g : Charges A ℓ N p a z o b c C)
    (hm : 0 < m) (hb : 0 < b) (hC : 1 ≤ C) (hw : c*(width m:ℝ) ≤ C)
    (ht : ∀ x ∈ A, L.level x ≤ h) (hd : D ≤ C*(b*size m ℓ N h)) :
    Covers p a (fun j : ↥(names L ℓ h A) => near z o b m ℓ N j.val)
      (fun j => b*size m ℓ N j.val.1) c C D := by
  intro i r hr hi
  obtain ⟨x,hx,hy,ha⟩ := g i
  obtain ⟨j,hj,h₁,h₂⟩ := scaled (ht x hx) hw hb (ha.trans hi) (hr.2.trans hd)
  refine ⟨⟨(j,index 0 (Experiment.Layout.radius m ℓ j) (L.position ℓ x)),?_⟩,
    h₁,h₂,offset hm hb hC x _ (Finset.mem_Icc.mp hj).1 hy⟩
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
