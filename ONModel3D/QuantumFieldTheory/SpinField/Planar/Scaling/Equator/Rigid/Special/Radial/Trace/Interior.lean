module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Exterior
import Mathlib.Tactic.Linarith

/-! Inside a disk the point field commutes weakly with the full
commutant of the disk algebra. The algebra of the separated
half-planes suffices, by bounded approximation on two vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set Metric UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Geometry.Pulse (position plane develop continuous_time continuous_position
  position_plane time_plane exists_small_develop)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.Notch (Outer)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {N : Set ℂ → VonNeumannAlgebra H} {r : ℝ}

variable {p : ℝ → H →L[ℂ] H} (g : Germ (travel T) p (Fin 3))
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (travel T x v) = travel T x (p a v))
    (hc : Clock (time (travel T)) p)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    {z v : H} {X : H →L[ℂ] H}
local notation "Φ" => g.heated (travel_shift T) hT
local notation "τ" => time (travel T)

include hT hc hsym

theorem patch_commute (S : Axis.Dilation.Space G T V)
    (hplane : ∀ D, IsOpen D → planeNet G.net D = N D)
    (hg : g.Local (sided N)) (hreal : g.Real) (hr : 0 < r) (f : Fin 3 → Test)
    (hf : ∀ k x, (f k).toFun x ≠ 0 → x ∈ innerRegion r)
    (y : ℂ) (hy : 3*r/4 < ‖y‖)
    (hX : X ∈ smooth τ (G.net.alg (patch y (r/32)))) :
    Preserves ((Φ).field hc f) X := by
  obtain ⟨i,hi⟩ := patch_inside hr hy
  have hu := (travel_shift T).time_group.mem_of_smooth hX
  have hs : 0 < r/32 := by positivity
  have ha : Away (travel T) (sided N) (r/32) f X := by
    intro k x hx
    refine ⟨side i (r/32),side_open _ _,fun _ ht => side_norm ht,?_⟩
    rw [sided_eq N i hs,← hplane _ (side_open _ _),planeNet_open G.net (side_open _ _)]
    exact space_move S (-x) (hi x (hf k x hx)) hu
  intro w
  exact ⟨⟨X w,smooth_orbit hX w.property⟩,rfl,
    field_away g (travel_shift T) hT hc hg hreal hsym hs ha
      (fun _ h => smooth_orbit hX h) (fun _ h => smooth_orbit (smooth_adjoint hX) h) w⟩

theorem interior (S : Axis.Dilation.Space G T V)
    (hplane : ∀ D, IsOpen D → planeNet G.net D = N D)
    (hN : Generated N) (ho : Outer N) (hg : g.Local (sided N)) (hreal : g.Real)
    (hz : z ∈ orbit τ) (hv : v ∈ orbit τ) (hX : X ∈ smooth τ (G.net.alg (near r)).commutant)
    (hr : 0 < r) (k : Fin 3) {x : ℝ × ℂ} (hx : x ∈ innerRegion r) :
    current g z X v k x = 0 := by
  refine vanishes (continuous_current g (travel_shift T) hT hc hsym hz hv hX)
    (inner_open r) ?_ k hx
  intro f hf
  have hcover {Y : H →L[ℂ] H} := patch_commute (X := Y) g hT hc hsym S hplane hg hreal hr f hf
  have hreach : (G.net.alg (near r)).commutant ≤ generated ((Φ).field hc f) :=
    reach S hplane hN ho hr fun y hy Y hY =>
      ⟨hcover y hy hY,hcover y hy (star_mem hY)⟩
  have hfield := (Φ).field_symmetric hc f (heated_real g (travel_shift T) hT hreal f)
  have hw := weak hfield (hreach ((travel_shift T).time_group.mem_of_smooth hX)) ⟨z,hz⟩ ⟨v,hv⟩
  rw [tested g (travel_shift T) hT hc hsym hz hv hX,ContinuousLinearMap.adjoint_inner_left,
    sub_eq_zero]
  exact (hfield ⟨z,hz⟩ ⟨X v,smooth_orbit hX hv⟩).trans hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
