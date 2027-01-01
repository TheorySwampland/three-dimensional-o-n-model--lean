module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Series

/-! Undo a single chart load before evaluating the symbol on a fixed
column. The same input germ works at every larger output width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period
open Magnetic.Germ (sample)
open Speed.Depth.Radial.Magnetic.Word.Layer (load_pos)
open Filter
open scoped Topology

variable {κ τ J : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    [CommRing J] [Algebra ℝ J]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable τ N r o V)
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    {u : Wide} {β : ℝ} {x : (Fin r → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (hb : u.val < β) (t : F.Tone)

local notation "C₀" => Speed.Depth.Radial.Magnetic.Word.Layer.load F β t

include hx h₀ hb

set_option maxRecDepth 4096 in
theorem flow_sample (i : Fin r) :
    sample D M (fun z => s.flow u.val β (x z) (Pi.single i 1) t) =
      (C₀)⁻¹ • read o u x D M s.motor.response (t.val.val,i) := by
  rw [read,← Grade.Gain.sample_scalar D M _ (analytic o u hx h₀ _ _)]
  refine Slot.Grid.congr D M ?_
  have ht := (sheet_analytic o u hx).continuousAt.tendsto
  rw [sheet_base o u h₀] at ht
  filter_upwards [ht.eventually s.response.eval] with z hz
  have he := s.flow_form u hb (x z) (Pi.single i 1) t (fun j v => hz j v)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same,one_mul] at he
  · exact (inv_mul_cancel_left₀ (Speed.Depth.Radial.Magnetic.Word.Layer.load_pos F β t).ne' _).symm.trans (congrArg ((C₀)⁻¹ * ·) he)
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,zero_mul]

theorem flow_row :
    (∑ i, π (sample D M (fun z => s.flow u.val β (x z) (Pi.single i 1) t)) * T i) =
      (C₀)⁻¹ • result D M π T u x s.motor.response t.val.val := by
  simp only [flow_sample s D M hx h₀ hb t,map_smul,smul_mul_assoc,result,row,Finset.smul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
