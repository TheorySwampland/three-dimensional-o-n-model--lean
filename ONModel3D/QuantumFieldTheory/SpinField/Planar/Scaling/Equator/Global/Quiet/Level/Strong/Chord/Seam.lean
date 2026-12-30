module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Seam
import Mathlib.Tactic.Linarith

/-! All the planar caps have removable rims. The complementary
side measured inside a frame is exactly the opposite circle algebra,
including at the straight chord. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Biarc Set Real Metric
open Strong.Opening (exterior exterior_open frameCharge)
open Refined.Cell (Seam)
open Corner (Rotations)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {G : Ground H} {ξ : ℝ → H} {M : Set ℂ → VonNeumannAlgebra H}
    {D F Y Z : Set ℂ} {p u a l w c : ℝ} {f : Frame} {z : ℂ}

local notation "𝓜" => planeNet G.net

theorem zero_seam (m : Seamless 𝓜) (hr : Rotations G ξ) (p u : ℝ) :
    Seam 𝓜 {z | value p u z = 0} := by
  by_cases hs : slope p u = 0
  · simpa only [value,hs,zero_mul,zero_sub,neg_eq_zero] using line_im m hr 0
  refine (quadratic_seam m hs 0 1 (-slope p u*p^2)).mono m ?_
    (isClosed_eq (continuous_value p u) continuous_const)
  rintro z (hz : slope p u * (p^2 - ‖z‖^2) - z.im = 0)
  change slope p u * ‖z‖^2 + 0*z.re + 1*z.im + -slope p u*p^2 = 0
  linarith only [hz]

theorem cap_seam (m : Seamless 𝓜) (hr : Rotations G ξ) (hp : p ∈ small) (u : ℝ) :
    Seam 𝓜 (frontier (cap p u)) := by
  refine Refined.Cell.rim_inter m
    (Refined.Cell.disk m 0 (show 0 < 4*p from mul_pos (by norm_num) hp.1))
    ((zero_seam m hr p u).mono m ?_ isClosed_frontier)
  exact fun _ hz => Eq.symm (frontier_lt_subset_eq continuous_const (continuous_value p u) hz)

theorem family (m : Seamless 𝓜) (hr : Rotations G ξ) (hp : p ∈ small) :
    Hinge.Family 𝓜 (cap p) (domain p) :=
  ⟨fun _ _ => cap_open _ _,fun u _ => cap_seam m hr hp u, inter_subset_left,
    fun _ hu => covered hp hu,common_mono hp⟩

theorem negative (h : value p u z < 0) : z ∈ exterior (cap p u) := by
  have hi : closure (cap p u) ⊆ {z | 0 ≤ value p u z} :=
    closure_minimal (fun _ hz => (show 0 < value p u _ from hz.2).le)
      (isClosed_le continuous_const (continuous_value p u))
  exact fun hz => h.not_ge (hi hz)

theorem exterior_eq (m : Seamless 𝓜) (hr : Rotations G ξ) (hf : IsOpen F)
    (hi : F ⊆ domain p) :
    𝓜 (exterior (cap p u) ∩ F) = 𝓜 ({z | value p u z < 0} ∩ F) := by
  refine le_antisymm ?_ (m.planar.isotone (inter_subset_inter_left _ (fun _ hz => negative hz)))
  rw [(zero_seam m hr p u).unbounded m ((exterior_open _).inter hf)]
  refine m.planar.isotone ?_
  rintro z ⟨⟨hz,hu⟩,hn⟩
  have he : value p u z ≠ 0 := hn
  have hl : value p u z ≤ 0 :=
    le_of_not_gt fun h => hz (subset_closure ⟨hi hu,h⟩)
  exact ⟨lt_of_le_of_ne hl he,hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
