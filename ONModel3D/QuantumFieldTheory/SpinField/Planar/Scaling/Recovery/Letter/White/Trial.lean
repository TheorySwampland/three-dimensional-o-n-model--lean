module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height

/-! # One local experiment for all sufficiently large tiles

Choose the coarse height grid to fit the separating shells, then the
precision scale. Only the last subdivision depends on that scale.
The resulting finite table handles every permitted pin pattern. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window

theorem trial {ν : Grid.Law} {η K ξ : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) K r)
    (hA : Ramp.Shell.Average ν) (hξ : 0 < ξ) :
    ∃ (q r : ℕ) (m : ℝ), 0 < q ∧ 0 < r ∧ 0 < m ∧ ∀ᶠ L : ℕ in atTop, ∀ c v : Site,
      (Piece.window ν c L q r).Trial volume (Piece.continuous_table q r m).measurable v ξ := by
  obtain ⟨n,ε,_,hε,h⟩ := Letter.Height.estimate hA hξ
  have hi : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨q,hq,hs,hb⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hi.eventually_le_const (by norm_num : (0:ℝ) < 1/10)).and
      (hi.eventually_le_const (div_pos (Block.Band.margin_pos n) (by norm_num : (0:ℝ) < 3))))).exists
  obtain ⟨m,hm,hL⟩ := ((eventually_gt_atTop (0:ℝ)).and (h (Piece.Index q))).exists
  obtain ⟨r,hr,hR⟩ := experiment hν ht hη hK hg hm hε hq hs
  refine ⟨q,r,m,hq,hr,hm,?_⟩
  filter_upwards [hR,hL] with L h₁ h₂
  intro c v J hJ
  exact h₂ hJ (Piece.height c L v hq hs hb) (gap ν c L q r m v J)
    (gap_test ν c L q r m v J) (h₁ c v J hJ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
