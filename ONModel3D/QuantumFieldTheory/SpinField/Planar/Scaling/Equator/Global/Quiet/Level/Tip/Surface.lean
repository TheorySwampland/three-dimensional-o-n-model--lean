module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Seam
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! The cutoffs used in the source rates have removable frontiers.
The tube is magnified into the physical chart and cut by a plane
section of the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Set Biarc
open Loop (patch)
open Refined.Cell (Seam rim_arc rim_union rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Pointwise RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {M : Set ℂ → VonNeumannAlgebra H} {z : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

theorem tube_open (hz : z ∈ patch) (a b : ℝ) : IsOpen (tube z a b) :=
  ((Physical.arc_nested a b).opened (ratio_mem hz)).smul₀ (orbit_pos hz).ne'

theorem tube_rim (m : Seamless M) (hz : z ∈ patch) (a b : ℝ) :
    Seam M (frontier (tube z a b)) := by
  let s := orbit z
  let C := Physical.arc a b (Loop.Ratio.radius z)
  have hs : 0 < s := orbit_pos hz
  have hw := rim_arc (m.placed hs) (ratio_mem hz) a b
  have he : frontier (tube z a b) = s • frontier C := by
    change frontier (s • C) = _
    rw [frontier,closure_smul₀' hs.ne',interior_smul₀ hs.ne',← smul_set_sdiff₀ hs.ne']
    rfl
  refine ⟨isClosed_frontier,?_⟩
  intro A ho hb
  have hi := hw.remove (ho.smul₀ (inv_ne_zero hs.ne')) (hb.smul₀ s⁻¹)
  change M (s • (s⁻¹ • A)) = M (s • ((s⁻¹ • A) \ frontier C)) at hi
  rw [he]
  rwa [smul_set_sdiff₀ hs.ne',smul_smul,mul_inv_cancel₀ hs.ne',one_smul] at hi

theorem horizontal_open (q : ℝ) : IsOpen {u : ℂ | q < -(stereo u 2)} :=
  isOpen_lt continuous_const (((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp stereo_continuous).neg)

theorem horizontal_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (q : ℝ) :
    Seam 𝓜 (frontier {u : ℂ | q < -(stereo u 2)}) := by
  have hn : triple 0 0 (-1) ≠ 0 := by
    intro h
    have h' : (-1:ℝ) = 0 := congrArg (fun y : Space => y 2) h
    norm_num at h'
  have he (y : Space) : ⟪triple 0 0 (-1),y⟫ = -y 2 := by
    rw [dot,Matrix.vec3_dotProduct,triple_zero,triple_one,triple_two]
    simp
  have hh := spherical m hr hn q
  simp only [he] at hh
  have hc : Continuous fun u => -(stereo u 2) :=
    ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp stereo_continuous).neg
  exact hh.mono m (fun _ h => Eq.symm (frontier_lt_subset_eq continuous_const hc h))
    isClosed_frontier

theorem front_open (hz : z ∈ patch) (h d q : ℝ) : IsOpen (front z h d q) :=
  (tube_open hz _ _).union ((tube_open hz _ _).inter (horizontal_open _))

theorem front_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hz : z ∈ patch)
    (h d q : ℝ) : Seam 𝓜 (frontier (front z h d q)) :=
  rim_union m (tube_rim m hz _ _) (rim_inter m (tube_rim m hz _ _) (horizontal_rim m hr _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
