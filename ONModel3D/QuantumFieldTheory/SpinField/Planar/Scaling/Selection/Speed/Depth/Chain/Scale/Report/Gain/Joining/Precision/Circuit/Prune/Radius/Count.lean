module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Disjoint balls pay for the number of selected probes on one extra octave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Network Network.Volume
open Chain.Scale.Report.Gain.Joining
open scoped Classical

variable {I : Type} [Fintype I] {p : I → Spot}

/-- Integrated volume up to twice the diameter of the selected probes. -/
def enlarged (p : I → Spot) :=
  let y i := (p i).y
  let r i := (p i).R
  omega y r (2 * diameter y r)

theorem Wide.count_by_volume (h : Wide p) :
    (Fintype.card I:ℝ) * (unitVolume * Real.log 2) ≤ enlarged p := by
  let y (i : I) (_ : Unit) := (p i).y
  let r (i : I) (_ : Unit) := (p i).R
  let R (i : I) := 2 * (p i).R
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => balls (y i) (r i) (R i)) := by
    have hb (i : I) : balls (y i) (r i) (R i) ⊆ Metric.ball (Network.Volume.center (p i).y) (R i) := by
      intro w hw
      obtain ⟨k,_,hk⟩ := Set.mem_iUnion.mp hw
      exact hk
    intro i _ j _ hij
    refine Disjoint.mono (hb i) (hb j) (Metric.ball_disjoint_ball ?_)
    rw [dist_center]
    unfold R
    have h' : 16*((p i).R+(p j).R) ≤
        QFTInfra.Foundation.radius ((p i).y-(p j).y) := h i j hij
    linarith only [h',(p i).start,(p j).start]
  have he (i : I) : omega (y i) (r i) (R i) = unitVolume * Real.log 2 := by
    rw [Flow.omega_single _ (p i).start (show (p i).R ≤ R i by
      unfold R
      linarith only [(p i).start])]
    rw [show R i / (p i).R = 2 from mul_div_cancel_right₀ _ (p i).start.ne']
  calc
    _ = ∑ i, omega (y i) (r i) (R i) := by simp [he]
    _ ≤ enlarged p := Precision.Forest.omega_many
        (fun i => (p i).start) (fun i _ _ => (p i).start)
        (fun i _ _ => ⟨i,rfl,le_rfl⟩) hd
        (fun i _ => mul_le_mul_of_nonneg_left (size_le (fun j => (p j).y) (fun j => (p j).R) i) (by norm_num))

def countRate : ℝ := 1 + (unitVolume * Real.log 2)⁻¹

theorem countRate_pos : 0 < countRate :=
  add_pos zero_lt_one (inv_pos.mpr (mul_pos unitVolume_pos (Real.log_pos (by norm_num))))

theorem Wide.bill_le_enlarged (h : Wide p) : bill p ≤ countRate * enlarged p := by
  have hm : 0 < unitVolume * Real.log 2 := mul_pos unitVolume_pos (Real.log_pos (by norm_num))
  have hc := (le_div_iff₀ hm).mpr h.count_by_volume
  rw [div_eq_inv_mul] at hc
  rw [bill,expense,countRate,add_mul,one_mul,add_comm (enlarged p)]
  refine add_le_add hc (Flow.omega_mono (fun i => (p i).start) ?_)
  exact le_mul_of_one_le_left (diameter_nonneg _ _) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
