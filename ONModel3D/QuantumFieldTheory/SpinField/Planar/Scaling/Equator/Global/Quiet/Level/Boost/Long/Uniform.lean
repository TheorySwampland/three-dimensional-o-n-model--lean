module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Pay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single uniform bound applies to every aperture and to
every width in the prescribed relative range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Real Filter Loop.Time
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {L δ C D Δ : ℝ} {F : ℝ → ℝ}

local notation "𝓜" => planeNet G.net

theorem uniform (q : Lower.Source G τ V) (hv : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ) (hc : Corner.Circles G)
    (hC : 0 ≤ C) (hu : Pivot.Uniform (ξ T) 𝓜 C)
    (hD : 0 ≤ D) (hδ : 0 < δ) (hp : Orbit.Priced (ξ T) 𝓜 L δ D) :
    Boost.Long (ξ T) 𝓜 (limit L) (fraction δ) (10^78*(C+D)) := by
  intro c h₀ a ha s hs w hw
  obtain ⟨p,m,h,h₁,h₂⟩ := choose h₀ ha hs hw
  have hm := h.rate_pos hC hD
  have hp' (r b : ℝ) := h.paid (r := r) (b := b) hC hD hδ hp h₁ h₂
  have hh : s ≤ radius a s := by unfold radius; linarith only [ha.1,hs.1]
  have h₃ := hp' (r := s/100) (b := w)
    ⟨by linarith only [h.pitch,h.small],by linarith only [hh,hs.1]⟩
    ⟨le_rfl,by linarith only [hw.1]⟩
  have ht := hp' (r := p/2) (b := 4*w)
    ⟨le_rfl,by linarith only [hh,h.pitch,h.small]⟩ ⟨by linarith only [hw.1],le_rfl⟩
  have ho := hp' (r := radius a s) (b := w)
    ⟨by linarith only [hh,h.pitch,h.small],le_rfl⟩ ⟨le_rfl,by linarith only [hw.1]⟩
  have h₄ := h₃.mono (show 10^20*rate C D s w ≤ 10^60*rate C D s w by linarith only [hm])
  refine (h.walk q hv hr hc (by positivity : 0 ≤ 10^60*rate C D s w)
    (h.seed ⟨q.planar,q.circles⟩ hr h₄)
    (fun _ => h.pay q hv hr hl hc hC hu ht ho (h.price hC hD))).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by unfold rate; ring)

theorem apertures (q : Lower.Source G τ V) (hv : ∀ t, Vacuum (ξ t))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ) (hc : Corner.Circles G)
    (hu : Pivot.Transverse G ξ F Δ) (hp : Orbit.Uniform G ξ F Δ) :
    Boost.Apertures G ξ F Δ := by
  obtain ⟨C,hC,hu'⟩ := hu
  obtain ⟨L,δ,D,hL,hδ,hD,hp'⟩ := hp
  refine ⟨limit L,fraction δ,10^78*(C+D),by unfold limit; positivity,
    by unfold fraction; positivity,by positivity,fun t ht => ?_⟩
  filter_upwards [hu' t ht,hp' t ht] with T hu'' hp''
  intro m b
  rw [mul_assoc,add_mul]
  exact uniform q (hv T) hr hl hc (by positivity) hu'' (by positivity) hδ hp''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
