module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the broad original window under a change of the last aperture.
The absolute length remains inside the sampled range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

variable {τ : Rates} {σ μ : ℝ}


theorem Motion.full (h : Motion τ M B σ m) (hd : Range B ρ L c x (τ.b_f*M/100))
    (hs : Shape B ρ L c Ω) (hy : ‖y‖ ≤ 4*(band τ M).L) :
    |Ω y| ≤ (M/2)/2 ∧ |Ω y| ≤ log (horizon τ M) := by
  have hu : ‖B⁻¹ • y‖ ≤ 4*exp (τ.b₄*M) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd.positive)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h.unit)).trans hy
  have hh := Chart.length_range (hs.normalize hd) hd.normalize
    (fun _ => by rw [sub_self,abs_zero]; exact zero_le_one) hu h.small h.spacing
  simp only [Unit.lengths,smul_inv_smul₀ hd.positive.ne'] at hh
  have he : |Ω y| ≤ log (horizon τ M) := by
    rw [horizon,log_exp]
    have ha := abs_add_le (Ω y-log B) (log B)
    rw [sub_add_cancel,abs_of_nonneg (log_nonneg h.unit)] at ha
    linarith only [ha,h.scale,hh,h.small,h.spacing]
  exact ⟨he.trans (h.room.trans_eq (by ring)),he⟩

theorem Motion.limited (h : Motion τ M B σ m) (hb : B ≤ 10)
    (hs : ShortShape B ℓ Ω) (hy : ‖y‖ ≤ 4*ℓ) :
    |Ω y| ≤ (M/2)/2 ∧ |Ω y| ≤ log (horizon τ M) := by
  have he : |Ω y| ≤ log (horizon τ M) := by
    rw [horizon,log_exp]
    linarith only [short_value hs ⟨h.unit,hb⟩ hy,h.spacing]
  exact ⟨he.trans (h.room.trans_eq (by ring)),he⟩

def shiftCost {T : Design ν G} (X : Choice T m p C) (D H : ℝ) :=
  11 * amount m X.H D X.A T.K * H^m

theorem shift_pos (X : Choice T m p C) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    0 < shiftCost X D H := by
  have hd := amount_pos X hD
  have hh := zero_lt_one.trans_le hH
  unfold shiftCost
  positivity

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
