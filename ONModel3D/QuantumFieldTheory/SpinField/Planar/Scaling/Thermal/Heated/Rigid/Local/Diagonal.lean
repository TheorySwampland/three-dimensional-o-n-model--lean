module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal.Ratio

/-! At a primary maximum, all sufficiently small fixed relative
separations have uniformly negligible dipole ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

theorem diagonal (b : Insertion.Base ν S hS p) (s : Sequence ν) (hs : s.Bounds) :
    s.Diagonal := by
  intro K _ ε hε
  by_contra h
  obtain ⟨d⟩ := Diagonal.select h
  obtain ⟨v,hv,hb,j,hj,ht⟩ := d.compact
  obtain ⟨k,Q,m,hk,hu,hn⟩ := s.subscale b (v := d.φ ∘ j) (u := d.u ∘ j)
    (fun i => d.pos (j i)) (d.grows.comp hj.tendsto_atTop) (d.small.comp hj.tendsto_atTop)
  let w := j ∘ k
  have hw := (hj.comp hk).tendsto_atTop
  have ht' := d.tracks (j := w) (m := m) hu (ht.comp hk.tendsto_atTop)
  have h₀ := Diagonal.ratio (φ := d.φ ∘ w) (a := d.a ∘ w) (b := d.b ∘ w)
    (z := d.center ∘ w) (K := 3*K) (m := m) hs (d.late.comp hw) hn (Ultrafilter.of_le atTop)
    (.of_forall fun i => d.center_box (w i)) hv hb ht'
  obtain ⟨i,hi⟩ := (h₀.abs.eventually_lt_const (by rwa [abs_zero] : |(0:ℝ)| < ε)).exists
  exact (d.bad (w i)).not_ge hi.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
