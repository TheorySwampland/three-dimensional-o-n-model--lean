module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Link.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bound both middle-disk errors at every dyadic scale with the same constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Filter
open Bow (Readout Listed Bounds)
open Latitude (belt)
open scoped Topology

variable {F : Readout} {t : ℝ × ℝ → ℝ} {D σ ε h w θ : ℝ}

theorem Ticket.links (g : Ticket F t D σ ε) : Links F t := by
  refine ⟨D,g.const,σ,g.power,ε,g.size.1,?_⟩
  intro h hh j hl
  have he := g.small hh
  have hh' : h ∈ Ioc (0:ℝ) (1/1000) := ⟨he.1,he.2.trans (by norm_num)⟩
  have hw : h/(2:ℝ)^j ∈ Ioc (0:ℝ) ε :=
    ⟨div_pos he.1 (by positivity),(div_le_self he.1.le
      (one_le_pow₀ (by norm_num))).trans hh.2⟩
  have hd (θ : ℝ) (ht : θ ∈ belt) :
      Bow.span θ h (j+1) ∈ Icc (h/(2:ℝ)^j/10) (h/(2:ℝ)^j) := by
    obtain ⟨ha,hb⟩ := Bow.span_size ht hh' j
    rw [Bow.span_half]
    rw [mul_comm (4:ℝ),← div_div] at ha
    rw [mul_div_assoc] at hb
    constructor <;> linarith only [ha,hb,hw.1]
  have plans (θ : ℝ) (ht : θ ∈ belt) := Port.links ht (g.small hw) (hd θ ht)
  exact ⟨g.reverse hw hl.1 hl.2.1 (fun θ ht => (plans θ ht).1),
    g.reverse hw hl.2.2.1 hl.2.2.2 (fun θ ht => (plans θ ht).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
