module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit.Tower
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Convert finite-row losses to spatial readings by setting the
observable to zero beyond the row. A full translated subbox never
has larger radius than its containing box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Trial.Relay.Angle (Invariant)
open Equator.Window.Ramp.Budget.Trial.Spatial (Scale)

theorem local_square (b : Length.Band) :
    Local b (Distance.square.score b (XY.freeState b)) := by
  have hν := XY.freeState_free (Length.in_band b.property).1.le
  exact ⟨Distance.square.continuous_score _ _, Distance.square.score_nonneg _ _,
    fun h => Distance.square.score_upper (inRegion_of_gibbs (free_isGibbs hν) _ _ le_rfl).window h,
    fun h _ _ he => Distance.square.score_boundary _ _ h he,
    fun h => Distance.square.score_compare (Invariant.full hν _) h, Shift.square b⟩

theorem local_deficit (b : Length.Band) : Local b (Deficit.loss b) :=
  ⟨Deficit.continuous_loss _, fun _ _ _ => (Deficit.loss_bound ..).1,
    fun _ _ => (Deficit.loss_bound ..).2.trans one_le_two, Deficit.boundary b,
    Deficit.compare (Length.in_band b.property).1.le, Shift.loss b⟩

private theorem radius_le {x y : Site} {l n : ℕ}
    (h : move y (box (2*l+1)) ⊆ move x (box (2*n))) : l ≤ n := by
  have hv := Finset.card_le_card h
  unfold move at hv
  rw [Finset.card_map, Finset.card_map, Pressure.box_card, Pressure.box_card] at hv
  by_contra! hn
  exact (Nat.pow_lt_pow_left (by omega) (by decide : 3 ≠ 0)).not_ge hv

variable {b : Length.Band} {A : Cost} {s : ℕ → ℝ} {K δ : ℝ} {r R : ℕ}

private theorem view_nonneg (h : Local b A) (r R n : ℕ) (o x : Site) (σ) :
    0 ≤ view A r R n o x σ := by
  unfold view
  split
  · exact h.nonneg _ _ _
  exact le_rfl

theorem Local.control (h : Local b A) (hs : Scale s δ K) (hr : 1 ≤ r)
    (hf : First b A s K r R) : Spatial.Control b s K r (view A r R) where
  continuous := by
    intro n o x _ _
    unfold view
    by_cases hn : n ≤ R
    · simp only [ite_eq_left hn]
      exact h.continuous _ _
    simp only [ite_eq_right hn]
    exact continuous_const
  nonneg _ _ := view_nonneg h _ _ _ _ _
  upper := by
    intro n o x hn hx σ
    unfold view
    split
    · exact h.upper (Distance.inner hn hx) σ
    exact zero_le_two
  locality := by
    intro n o x hn hx σ τ he
    unfold view
    split
    · exact h.wall (Distance.inner hn hx) (fun i hi =>
        he i (Prediction.surround _ _ (Finset.mem_sdiff.mp hi).1))
    rfl
  first := by
    intro n o x hn hx
    by_cases hR : n ≤ R
    · simpa only [view,ite_eq_left hR] using hf hn hR hx
    simp only [view,ite_eq_right hR,integral_zero]
    exact div_nonneg (mul_nonneg (zero_le_one.trans hs.constant)
      (hs.positive n (by omega)).le) (hs.positive r hr).le
  compare := by
    intro l n o x y _ _ _ hy _ _ σ
    by_cases hn : n ≤ R
    · have hl := (radius_le hy).trans hn
      simp only [view,ite_eq_left hn,ite_eq_left hl]
      exact h.compare ((Prediction.move_inside (by rw [Prediction.gap_self,zero_add]; exact Nat.le_succ _)).trans hy) σ
    rw [view,ite_eq_right hn]
    exact integral_nonneg (view_nonneg h r R l y x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
