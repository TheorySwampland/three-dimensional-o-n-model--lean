module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Angular.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Reading
import Mathlib.Tactic.Ring

/-! Invariance of the two vectors under spherical rotations turns
the geometric first variation into two inequalities on the readings.
The two signs use opposite displacements of the centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Angular

open Filter Metric Real Set
open scoped Topology ComplexConjugate

variable {a b α β c d r s t h B C K L ε : ℝ} {v z : ℂ}

open Shape (Room region value outer reading_fixed)
open Corner.Average (Moves)
open Corner.Mix (reading reading_mono Admissible)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ}

private theorem increase (w : Room a b α β) (hg : Rotations G ξ) (hΩ : ‖G.vacuum‖ = 1)
    (hx : Admissible (outer G b) (ξ T) G.vacuum) (f : C(Circle, ℝ)) (v : ℂ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∈ Ioo α β,
      value G (ξ T) a b r (h • f) ≤
        value G (ξ T) a b r (h • (f + tilt v + ContinuousMap.const Circle ε)) := by
  filter_upwards [rotate_subset w f v hε] with h he
  obtain ⟨U,hU,hξ,hA⟩ := spin_action hg v h
  intro r hr
  obtain ⟨hd,hs⟩ := he r hr
  have hi := hA _ (w.open_region _ _) (w.bounded_region _ _)
    ((w.bounded_region _ _).subset hs) hd
  rw [value,value,← reading_fixed U (hξ T) hU,hi]
  exact reading_mono (hx.mono hΩ (planeNet_monotone _ (w.region_subset _ _))) hΩ
    (planeNet_monotone _ hs)

theorem moves (w : Room a b α β) (hg : Rotations G ξ) (hΩ : ‖G.vacuum‖ = 1)
    (hx : Admissible (outer G b) (ξ T) G.vacuum) :
    Moves (value G (ξ T) a b) α β := by
  intro f v ε hε
  let g := f + tilt v - ContinuousMap.const Circle ε
  have he : g + tilt (-v) + ContinuousMap.const Circle ε = f := by
    ext z
    change f z + (v*(z:ℂ)).re - ε + (-v*(z:ℂ)).re + ε = f z
    rw [neg_mul,Complex.neg_re]
    ring
  have hl := increase w hg hΩ hx g (-v) hε
  rw [he] at hl
  filter_upwards [hl,increase w hg hΩ hx f v hε] with h h₁ h₂
  exact fun r hr => ⟨h₁ r hr,h₂ r hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Angular
