module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Test

/-! # Local free-box prediction for the actual piecewise constant windows

The refinement is fixed after choosing the height scale. Every realization
of all heights then obeys the same two-sided shell estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory ProbabilityTheory InformationTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open Letter.Window (Near)
open Piece (Heights window table continuous_table cells rooms tag)
open scoped ENNReal

def gap (ν : Grid.Law) (c : Site) (L q r : ℕ) (m : ℝ) (v : Site) (J : Finset Site)
    (e : Near → Heights q) : ℝ :=
  Block.meanGap c L ((window ν c L q r).panel (table q r m) v e)
    ((window ν c L q r).panel_measurable (continuous_table q r m).measurable v e) v J

theorem gap_test (ν : Grid.Law) (c : Site) (L q r : ℕ) (m : ℝ) (v : Site) (J : Finset Site) :
    Stress.Fixed.Gap.Report.Test (gap ν c L q r m v J) 2 :=
  Block.meanGap_test c L v J ((window ν c L q r).panel_joint (continuous_table q r m).measurable v)

theorem gap_nonneg (ν : Grid.Law) (c : Site) (L q r : ℕ) (m : ℝ) (v : Site) (J : Finset Site)
    (e : Near → Heights q) : 0 ≤ gap ν c L q r m v J e :=
  integral_nonneg fun _ => tvDist_nonneg

private theorem gap_reading (ν : Grid.Law) (c : Site) (L q r : ℕ) {m : ℝ} (hm : 0 < m)
    (v : Site) (J : Finset Site) (e : Near → Heights q) :
    gap ν c L q r m v J e =
      Block.meanGap c L (signal (cells c L v q r) (Piece.amplitude ν L m e))
        (fun i => (continuous_signal _ _ i).measurable) v J := by
  have lift {I : Type} [Fintype I] {S T : I × Fin 2 → Observable}
      (hs : ∀ i, Measurable (S i)) (ht : ∀ i, Measurable (T i)) (he : S = T) :
      Block.meanGap c L S hs v J = Block.meanGap c L T ht v J := by
    subst T
    rfl
  exact lift _ _ (Piece.panel_eq ν c L q r v hm e)

variable {ν : Grid.Law} {η K m ε : ℝ} {q : ℕ}

theorem experiment (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) K r)
    (hm : 0 < m) (hε : 0 < ε) (hq : 0 < q) (hs : (q : ℝ)⁻¹ ≤ 1/10) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ L : ℕ in atTop, ∀ c v : Site, ∀ J ∈ Block.pinsets v,
      ∀ e : Near → Heights q,
      ENNReal.ofReal (gap ν c L q r m v J e ^ 2) ≤
        2 * (ENNReal.ofReal ε + Block.Band.info ν c L v J false
          (Letter.Height.panel (rooms c L v q) (tag c L v q) m e false) +
          Block.Band.info ν c L v J true
            (Letter.Height.panel (rooms c L v q) (tag c L v q) m e true)) := by
  obtain ⟨d,hd,hD⟩ := estimate hν ht hη hK hg (show 0 < 2*m by positivity) hε
  have hr₀ : Tendsto (fun r : ℕ => (r : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop (0:ℕ)).and (hr₀.eventually_le_const hd)).exists
  refine ⟨r,hr,?_⟩
  filter_upwards [hD] with L hL
  intro c v J hj e
  rw [gap_reading ν c L q r hm]
  exact hL (Piece.white (Threshold.boxSum_pos hν _) hm hq hs hr hr' c v e) J hj _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
