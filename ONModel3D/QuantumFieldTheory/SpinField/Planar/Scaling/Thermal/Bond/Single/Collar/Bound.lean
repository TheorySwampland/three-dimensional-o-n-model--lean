module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Unit

/-! For every critical cluster the true exterior projection of a small shell is bounded by a single adjacent open shell prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar

open MeasureTheory Critical Critical.Interaction Filter NonGaussian
open Stress.Fixed Stress.Fixed.Construction.Displacement.Report
open Planar.Recovery.Block
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {b r : ℝ} {F : Bond.Test}
variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Uniqueness.Realizes ν S f u Q)
include hν hS hf h

theorem unit_bound (hF : ‖F‖ ≤ 1) (hA : Annular b F) (hb : b < 1/8)
    (hl : 3/16 < r) (hr : r < 1/4) :
    ‖Outer.predict (1/4) (probe Q F)‖^2 ≤ ‖project (4*r) (probe Q F)‖^2 := by
  by_contra! hbad
  obtain ⟨ε,hε,hgap⟩ : ∃ ε : ℝ, 0 < ε ∧
      ‖project (4*r) (probe Q F)‖^2 + ε < ‖Outer.predict (1/4) (probe Q F)‖^2 - ε :=
    ⟨_,div_pos (sub_pos.mpr hbad) (by norm_num : (0:ℝ) < 3),by linarith only [hbad]⟩
  let a := fun i => reciprocal (u i) (h.pos i)
  have ht := h.strict.tendsto_atTop
  have hv : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have ha := Ratio.tendsto_atBot_of_vanishing hv
  have ho : IsOpen (shell (4*r)) := isOpen_Ioo.preimage Collision.radius_continuous
  obtain ⟨hs,hp,hw,hR,K,hK,hk⟩ := Barrier.physical hν hS hf ho
  obtain ⟨M,hM,hm⟩ := panel hν hl hr (half_pos hε)
  obtain ⟨m,C,hC,ht'⟩ := Compression.uniform hν hp hw hR (compact_set r) hM
    (by positivity : 0 < ε/2/2/(2*(1:ℝ)+2)) hK
  have hq := sample_bound hS h.limit.1 ha hs (compact_set r) (inside hl hr)
    F m hC (half_pos (half_pos hε))
  have hb' := Barrier.lower (G := fun i => sample ν hS f (a i) F)
    hν h.limit.1 (strong_read hS f h.pos ν Q F) 1 hε
  obtain ⟨i,hi,hi',hi'',hqi,hbi⟩ := ((ht.eventually hm).and
    ((ha.eventually hk).and ((ha.eventually ht').and (hq.and hb')))).exists
  obtain ⟨Y,hy,hy',he⟩ := hi (h.pos i)
  obtain ⟨W,_,hW⟩ := hi'' _ hi' Y hy hy'
  have hZ := Barrier.sample_test ν hS f (a i) hF
  obtain ⟨q,hg,hg'⟩ := he _ hZ (Barrier.supported ν hS f (h.pos i) hb hA)
  obtain ⟨p,hp',he'⟩ := hW q hg
  have hG := (Gaussian.smooth_test hg).comp
    (White.Predict.continuous_vector (Recovery.Panel.mass ν (a i)) Y).measurable
  have hH := W.test (noise := White.noise) hp'
  have hh := Barrier.Limit.perturb ν.toMeasure zero_le_one hZ hG hH he' (hqi W p hp')
  have hu := (Barrier.Limit.score_eq ν.toMeasure hZ hG).symm.trans_le hh
  exact (hbi.trans_le (hg'.trans ((add_le_add hu le_rfl).trans_eq
    (by rw [add_assoc,add_halves])))).not_ge hgap.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
end
