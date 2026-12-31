module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The symmetric sum fixes the density even at a hemisphere.
The remaining condition is its agreement with the modular difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt

open Set Metric Filter Real
open Surface (State one)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ} {x Ω : H}
    {κ b s r : ℝ} {step v : ℕ → ℝ} {E : Set ℂ}

def difference (B : VonNeumannAlgebra H) (x Ω : H) :=
  Corner.Mix.reading B x Ω - Corner.Mix.reading B.commutant x Ω

def density (r y : ℝ) := y * sin r / (2*π*(1 + cos r ^ 2))

theorem recover (hr : r ∈ Ioo 0 π) (y : ℝ) :
    flux r (fun _ => density r y) + flux (π-r) (fun _ => density r y) = y ∧
    (1 + cos r ^ 2) * (flux r (fun _ => density r y) - flux (π-r) (fun _ => density r y)) =
      -(2*cos r*y) := by
  have hs := sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hp := pi_pos
  have hc : 0 < 1 + cos r ^ 2 := by linarith only [sq_nonneg (cos r)]
  rw [uniform,uniform,cos_pi_sub,sin_pi_sub,density]
  constructor <;> field_simp <;> ring

def Agrees (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ) (step : ℕ → ℝ)
    (E : Set ℂ) (r : ℝ) : Prop :=
  (1 + cos r ^ 2) * difference (M E) x Ω = -(2*cos r*double M x Ω κ step E)

theorem Agrees.fluxes (h : Agrees M x Ω κ step E r) (hr : r ∈ Ioo 0 π) :
    let d := density r (double M x Ω κ step E)
    one M x Ω κ step E = flux r (fun _ => d) ∧
    other (M E) x Ω (one M x Ω κ step E) = flux (π-r) (fun _ => d) := by
  obtain ⟨ha,hb⟩ := recover hr (double M x Ω κ step E)
  have hc : 0 < 1 + cos r ^ 2 := by linarith only [sq_nonneg (cos r)]
  have he := mul_left_cancel₀ hc.ne' (Eq.trans h hb.symm)
  have hd : one M x Ω κ step E - other (M E) x Ω (one M x Ω κ step E) =
      difference (M E) x Ω := by unfold difference other; ring
  dsimp only
  rw [← hd] at he
  change _ = one M x Ω κ step E + other (M E) x Ω (one M x Ω κ step E) at ha
  constructor <;> linarith only [he,ha]

local notation "P" => placed (planeNet G.net) s

theorem accurate [TopologicalSpace.SeparableSpace H]
    (h : State G x s) (hw : Window κ E) (hb : Surface.Budget P x G.vacuum κ step E)
    (hv : Surface.Sequence P x G.vacuum κ step E v)
    (hr : r ∈ Ioo 0 π) (ha : Agrees P x G.vacuum κ step E r) :
    Accurate P x G.vacuum κ step E r := by
  have hl := converge h hw hb hv
  have ho := (hl.sub_const (Corner.Mix.reading (P E) x G.vacuum)).add_const
    (Corner.Mix.reading (P E).commutant x G.vacuum)
  obtain ⟨hi,he⟩ := ha.fluxes hr
  refine ⟨v,fun _ => density r (double P x G.vacuum κ step E),hv,?_,?_⟩
  · simp only [← hi]
    simpa only [sub_self] using hl.sub_const (one P x G.vacuum κ step E)
  simp only [← he]
  simpa only [other,sub_self] using ho.sub_const (other (P E) x G.vacuum (one P x G.vacuum κ step E))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt
end
