module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Ancestor

/-! The spherical gap of all marks costs at most a constant per ancestor name, independent of the smallest marked scale. -/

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

variable {ι : Type} [Fintype ι] {p : ι → Space} {a : ι → ℝ}

theorem Charges.bound (g : Charges A ℓ N p a z o b c C)
    (hm : 0 < m) (hb : 0 < b) (hc : 0 < c) (hC : 1 ≤ C) (hw : c*(width m:ℝ) ≤ C)
    (ht : ∀ x ∈ A, L.level x ≤ h) (hd : D ≤ C*(b*size m ℓ N h)) :
    total p a D ≤ (names L ℓ h A).card * fee c C := by
  have ha := (g.cover hm hb hC hw ht hd).bound hc (zero_lt_one.trans_le hC)
    (fun _ => chart_norm ..) (fun _ => mul_pos hb (size_pos ..)) (g.positive hb hc)
  rwa [Fintype.card_coe] at ha

theorem names_bound (hm : 0 < m) (hb : 0 < b) (hc : 0 < c) (hC : 1 ≤ C)
    (hw : c*(width m:ℝ) ≤ C) (ht : ∀ x ∈ A, L.level x ≤ h)
    (hd : D ≤ C*(b*size m ℓ N h)) {a : ↥A → ℝ}
    (ha : ∀ x, c * (b*size m ℓ N (L.level x.val)) ≤ a x)
    (z : Space) (o : Shield.Lattice.Space) :
    total (fun x : ↥A => placed z o b (point L ℓ N x.val)) a D ≤
      (names L ℓ h A).card * fee c C := by
  refine Charges.bound (z:=z) (o:=o) ?_ hm hb hc hC hw ht hd
  intro x
  refine ⟨x.val,x.property,?_,ha x⟩
  rw [dist_self]
  exact mul_nonneg (sub_nonneg.mpr hC) (mul_pos hb (size_pos ..)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
