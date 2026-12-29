module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Port.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.SlitWide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read the entire lip within the retained condition. Its size controls
the distance from the unmeasured remainder to the end of the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

namespace Port

variable {A C T : Set ℂ} {s q : ℝ} {x : ℂ}

def chart (u : Port s A C T) (z : ℂ) := (z-u.p)*u.e
def lip (u : Port s A C T) (q : ℝ) := Chart.lip u.chart (ρ*s) (q*(ρ*s))
def high (u : Port s A C T) (q : ℝ) := Chart.high u.chart (ρ*s) (q*(ρ*s))
def low (u : Port s A C T) := Chart.low u.chart (ρ*s)

variable (u : Port s A C T)

theorem rigid : Front.Rigid u.chart := Chart.rigid u.unit u.p

theorem window_lip (q : ℝ) : Sweep.Window (u.lip q) := Chart.window_lip u.rigid ..
theorem window_high (q : ℝ) : Sweep.Window (u.high q) := Chart.window_high u.rigid ..
theorem window_low : Sweep.Window u.low := Chart.window_low u.rigid ..

theorem norm (x : ℂ) : ‖u.chart x‖ = ‖x-u.p‖ := by
  rw [chart,norm_mul,u.unit,mul_one]

theorem price {S : Finset Sweep.Site → ℝ} (ht : TranslationInvariant S) (q : ℝ) :
    Arm.Buffer.price S (u.lip q) (u.high q) u.low =
      G S (ρ*s) (ρ*s/8) (q*(ρ*s)) :=
  Chart.price ht u.rigid ..

theorem close (hs : 0 < s) (hu : q ≤ 1/8000)
    (hx : x ∈ u.lip q ∪ u.high q ∪ u.low) : ‖x-u.p‖ < 2*ρ*s := by
  have hρ : 0 < ρ*s := by unfold ρ; positivity
  have hq : q*(ρ*s) ≤ ρ*s := mul_le_of_le_one_left hρ.le (by linarith)
  rw [← u.norm, mul_assoc]
  exact Chart.close hq hx

theorem clear (hs : 0 < s) (hu : q ≤ 1/8000) :
    Disjoint A (u.lip q ∪ u.high q ∪ u.low) :=
  disjoint_left.mpr fun _ hx hz => u.localAT _ (u.close hs hu hz) (Or.inl hx)

theorem upper (hs : 0 < s) (hu : q ≤ 1/8000) : u.high q ⊆ C :=
  fun z hz => (u.localC z (u.close hs hu (Or.inl (Or.inr hz)))).mpr hz.2

theorem lower (hs : 0 < s) : Disjoint (C ∪ T) u.low := by
  apply disjoint_left.mpr
  intro z hz h
  have hn := u.close hs (le_refl (1/8000:ℝ)) (Or.inr h)
  rcases hz with hC|hT
  · exact ((u.localC z hn).mp hC).not_gt h.2
  exact u.localAT z hn (Or.inr hT)

theorem near (hs : 0 < s) (hu : q ≤ 1/8000) (hx : x ∈ C)
    (h : ‖x-u.p‖ < 2*gap q s) : x ∈ u.lip q := by
  have hρ : 0 < ρ*s := by unfold ρ; positivity
  have hb := mul_le_mul_of_nonneg_right hu hρ.le
  unfold gap at h
  have ha := u.norm x
  have h₁ := (u.localC x (by linarith only [h,hb,hρ])).mp hx
  refine ⟨(Complex.abs_re_le_norm _).trans_lt ?_,h₁.le,?_⟩
  · linarith only [h,ha,hb,hρ]
  exact (le_abs_self _).trans_lt ((Complex.abs_im_le_norm _).trans_lt
    (by linarith only [h,ha,norm_nonneg (x-u.p)]))

theorem apart (v : Port s A C T) (hs : 0 < s) (hu : q ≤ 1/8000)
    (hd : 6*ρ*s ≤ ‖u.p-v.p‖) :
    Disjoint (u.lip q ∪ u.high q ∪ u.low) (v.lip q ∪ v.high q ∪ v.low) := by
  apply disjoint_left.mpr
  intro z hz hz'
  have he := (norm_sub_le_norm_sub_add_norm_sub u.p z v.p)
  rw [norm_sub_rev u.p z] at he
  linarith only [hd,he,norm_nonneg (z-u.p),u.close hs hu hz,v.close hs hu hz']

end Port

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
