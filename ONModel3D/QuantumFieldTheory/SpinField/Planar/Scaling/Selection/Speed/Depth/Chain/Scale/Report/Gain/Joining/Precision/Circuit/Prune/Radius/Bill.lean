module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius.Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common geometric charge splits into the internal gaps and a single exterior volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius
open Network Network.Volume
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {I J T : Type} {κ : I → Type} {H : ℝ}
    [Fintype I] [Fintype J] [Fintype T] [∀ i, Fintype (κ i)]
    {y : ∀ i, κ i → Point 2} {s : ∀ i, κ i → ℝ} {R : I → ℝ}
    {z : J → Point 2} {a : J → ℝ} {p : T → Spot}

def reachFactor (H : ℝ) : ℝ := 6*(H+1)*(2*H+1)
def exteriorRate (H : ℝ) : ℝ := 27 * (1 + 8*unitVolume*Real.log (reachFactor H))
def reachRate (H : ℝ) : ℝ := countRate * (H+1)^3 * exteriorRate H

theorem reachFactor_large (hH : 0 ≤ H) : 1 ≤ reachFactor H := by
  unfold reachFactor
  nlinarith only [hH,sq_nonneg H]

theorem exteriorRate_large (hH : 0 ≤ H) : 1 ≤ exteriorRate H := by
  have h := Real.log_nonneg (reachFactor_large hH)
  have hv := unitVolume_pos
  unfold exteriorRate
  linarith only [show 0 ≤ 8*unitVolume*Real.log (reachFactor H) by positivity]

theorem reachRate_pos (hH : 0 ≤ H) : 0 < reachRate H :=
  mul_pos (mul_pos countRate_pos (by positivity)) (zero_lt_one.trans_le (exteriorRate_large hH))

theorem enlarged_split (h : ∀ t, Reaches y s z a H (p t))
    (hH : 0 ≤ H) (hy : Rooted y R z a) (ha : ∀ j, 0 < a j) (hs : ∀ i k, 0 < s i k) :
    countRate * enlarged p ≤ reachRate H * (expense z a + ∑ i, omega (y i) (s i) (R i)) := by
  let D := diameter (fun t => (p t).y) (fun t => (p t).R)
  have hD : 0 ≤ D := diameter_nonneg _ _
  have hD' : 3*((H+1)*(2*D)) ≤ reachFactor H * diameter z a := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Reaches.diameter h hH) zero_le_two) (by positivity : 0 ≤ H+1)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
    unfold reachFactor
    ring
  have he : 27*omega z a (3*((H+1)*(2*D))) ≤ exteriorRate H * expense z a := by
    rw [exteriorRate,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Flow.omega_mono ha hD').trans
      (omega_enlarged ha (reachFactor_large hH))) (by norm_num)
  have hf := (Reaches.covered h).omega hH (fun t => (p t).start) (fun t => hs t.1 t.2)
    (show 0 ≤ 2*D by positivity)
  have hh := hy.omega_rooted ha hs (show 0 ≤ (H+1)*(2*D) by positivity)
  rw [reachRate,mul_assoc,mul_assoc, mul_add (exteriorRate H)]
  refine mul_le_mul_of_nonneg_left (hf.trans
    (mul_le_mul_of_nonneg_left (hh.trans ?_) (by positivity))) countRate_pos.le
  exact add_le_add he (le_mul_of_one_le_left
    (Finset.sum_nonneg fun _ _ => Volume.nonneg _ _ _) (exteriorRate_large hH))

theorem Wide.bill_split (hp : Wide p) (h : ∀ t, Reaches y s z a H (p t))
    (hH : 0 ≤ H) (hy : Rooted y R z a) (ha : ∀ j, 0 < a j) (hs : ∀ i k, 0 < s i k) :
    bill p ≤ reachRate H * (expense z a + ∑ i, omega (y i) (s i) (R i)) := by
  exact hp.bill_le_enlarged.trans (enlarged_split h hH hy ha hs)

theorem nested_bill (h : ∀ t, Reaches y s z a H (p t))
    (hH : 0 ≤ H) (hy : Rooted y R z a) (ha : ∀ j, 0 < a j) (hs : ∀ i k, 0 < s i k) :
    bill p ≤ Fintype.card T + reachRate H * (expense z a + ∑ i, omega (y i) (s i) (R i)) := by
  have h₁ : 1 ≤ countRate :=
    le_add_of_nonneg_right (inv_nonneg.mpr
      (mul_nonneg unitVolume_pos.le (Real.log_nonneg one_le_two)))
  rw [bill,expense]
  refine add_le_add le_rfl (le_trans ?_ (enlarged_split h hH hy ha hs))
  refine le_trans ?_ (le_mul_of_one_le_left (show 0 ≤ enlarged p from Volume.nonneg _ _ _) h₁)
  exact Flow.omega_mono (fun i => (p i).start)
    (le_mul_of_one_le_left (diameter_nonneg _ _) one_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
