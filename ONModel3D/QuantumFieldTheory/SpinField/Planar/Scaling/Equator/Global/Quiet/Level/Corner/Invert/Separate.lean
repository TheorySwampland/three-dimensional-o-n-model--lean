module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Separate
public import UniqueCFT.Geometry.Pulse.DevelopBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At a point outside a disk that contains the centre there is a wedge at
spacelike distance from the disk. The wedge has duality for the magnetic field,
so its invariant operators are magnetic lifts, and the conjugation moves them
away from the reflection of the disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Set Metric
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Projection.Inversion (point twice separation)
open Rigid.Special.Axis.Margin (wedgeCoordinates wedgeCoordinates_apply)
open Rigid.Special.Axis.MagneticNet
open UniqueCFT.Diamond (minkowski)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Pulse (develop isOpen_develop shadow position time plane exists_small_develop)
open UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge

private theorem position_eq (x : Point 2) : position (wedgeCoordinates x) = ⟨x 2,x 1⟩ := by
  rw [wedgeCoordinates_apply]
  refine Complex.ext rfl ?_
  change (x 1 - x 0 + (x 1 + x 0)) / 2 = x 1
  ring

private theorem time_eq (x : Point 2) : time (wedgeCoordinates x) = x 0 := by
  rw [wedgeCoordinates_apply]
  change (x 1 + x 0 - (x 1 - x 0)) / 2 = x 0
  ring

private theorem interval_eq (x : Point 2) :
    -minkowski x x = ‖position (wedgeCoordinates x)‖ ^ 2 - |time (wedgeCoordinates x)| ^ 2 := by
  rw [position_eq, time_eq, Complex.sq_norm, Complex.normSq_mk, sq_abs, minkowski]
  ring

private theorem spacelike_eq (x y : Point 2) :
    spacelike (wedgeCoordinates x) (wedgeCoordinates y) ↔ minkowski (x - y) (x - y) < 0 := by
  rw [wedgeCoordinates_apply, wedgeCoordinates_apply, spacelike_iff, minkowski]
  change _ ↔ (x 0 - y 0) * (x 0 - y 0) - (x 1 - y 1) * (x 1 - y 1) - (x 2 - y 2) * (x 2 - y 2) < 0
  constructor <;> intro h <;> linarith only [h]

private theorem point_coordinates (x : Point 2) :
    position (wedgeCoordinates (point false x)) = (-minkowski x x)⁻¹ • position (wedgeCoordinates x) ∧
      |time (wedgeCoordinates (point false x))| = |(-minkowski x x)⁻¹| * |time (wedgeCoordinates x)| := by
  have h (i : Fin 3) : point false x i = (-minkowski x x)⁻¹ * Projection.Inversion.turn false x i := rfl
  have ht (i : Fin 3) (hi : i ≠ 0) : Projection.Inversion.turn false x i = x i := by
    change Critical.Reconstruction.timeMirror x i = x i
    rw [Critical.Reconstruction.timeMirror_apply]
    simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection, hi]
  constructor
  · rw [position_eq, position_eq, h, h, ht 1 (by decide), ht 2 (by decide)]
    refine Complex.ext ?_ ?_ <;> simp
  · rw [time_eq, time_eq, h, abs_mul, Projection.Inversion.turn_time]

/-- The reflection of the development of a disk that does not contain the centre. -/
theorem develop_reflect {A B : Set ℂ} (h₀ : (0 : ℂ) ∉ A) (h : ∀ z ∈ A, Corner.flip z ∈ B) {x : Point 2}
    (hx : wedgeCoordinates x ∈ develop A) :
    minkowski x x < 0 ∧ wedgeCoordinates (point false x) ∈ develop B := by
  have hs : closedBall (position (wedgeCoordinates x)) |time (wedgeCoordinates x)| ⊆ A := hx
  have hl : |time (wedgeCoordinates x)| < ‖position (wedgeCoordinates x)‖ := by
    by_contra! hc
    exact h₀ (hs (mem_closedBall.mpr (by rwa [dist_zero_left])))
  have hk : 0 < ‖position (wedgeCoordinates x)‖ ^ 2 - |time (wedgeCoordinates x)| ^ 2 := by
    rw [sub_pos]
    exact pow_lt_pow_left₀ hl (abs_nonneg _) two_ne_zero
  have hm := interval_eq x
  refine ⟨by linarith only [hm,hk],?_⟩
  obtain ⟨h₁,h₂⟩ := point_coordinates x
  change closedBall _ |_| ⊆ B
  rw [h₁, h₂, hm, abs_of_pos (inv_pos.mpr hk), inv_mul_eq_div]
  intro z hz
  have h₃ := h _ (hs (flip_closedBall (abs_nonneg _) hl hz))
  rwa [flip_twice] at h₃

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {V : JointDistribution 2 (Fin 2)}
    {S : System A (windows (5/4))} {hl : A.IsLocal} {hw : A.Represents V} {hV : IsWightmanMultiplet V}
    {G : Ground H} {J : E →ₗᵢ[ℂ] H} {C : Conjugation H} {l : Flow (Motion H)}
    {U : Subgroup (Motion H)}

theorem separates (h : LocalEmbedding (ground S hl hw hV) G J) (K : Kinematics (ground S hl hw hV))
    (ht : Turns A J C l) (hc : Centred G C l)
    (hf : ∀ y, (∀ u : U, u.val y = y) ↔ y ∈ Set.range J)
    (hm : ∀ (u : U) O, IsOpen O → conjugate u.val (G.net.alg O) ≤ G.net.alg O) :
    Separates (planeNet G.net) U C := by
  intro w y r h₀ hy
  obtain ⟨p,L,hL,hyW,hs⟩ := separating_wedge (pos_of_mem_ball h₀) hy
  obtain ⟨δ,hδ,hsub⟩ := exists_small_develop (wedge_open p L hL) hyW
  refine ⟨δ,hδ,fun B hB hu x ρ hρ hx hflip => ?_⟩
  rw [planeNet_open _ isOpen_ball] at hB ⊢
  have hBW := G.net.mono hsub hB
  obtain ⟨X,hX,ha,_⟩ := (fixed_frame p L hL h K (fun u : U => u.val) hf
    (fun u => hm u _ (wedge_open p L hL)) hBW).mp hu
  have hneg (v : Point 2) (hv : wedgeCoordinates v ∈ wedge p L hL) : minkowski v v < 0 := by
    have h₁ : wedgeCoordinates 0 ∈ develop (ball w r) := by
      rw [map_zero]
      change closedBall (position 0) |time 0| ⊆ ball w r
      have h₂ : position (0 : UniqueCFT.Geometry.Wedge.Point) = 0 := by simp [position, Complex.ext_iff]
      have h₃ : time (0 : UniqueCFT.Geometry.Wedge.Point) = 0 := by simp [time]
      rw [h₂, h₃, abs_zero, closedBall_zero]
      exact singleton_subset_iff.mpr h₀
    have h₂ := (spacelike_eq _ _).mp (hs _ h₁ _ hv)
    have h₃ : minkowski (0 - v) (0 - v) = minkowski v v := by simp [minkowski]
    rwa [h₃] at h₂
  have hx₀ : (0 : ℂ) ∉ ball x ρ := by
    rw [mem_ball, dist_zero_left]
    exact hx.not_gt
  refine wedge_commute h ht hc (wedge_open p L hL) (isOpen_develop isOpen_ball)
    (wedge_standard p L hL G).2 hneg (fun v hv q hq => ?_) hX hBW ha
  obtain ⟨u,rfl⟩ := wedgeCoordinates.surjective q
  obtain ⟨hu₁,hu₂⟩ := develop_reflect hx₀ hflip hq
  have hv₁ := hneg v hv
  have h₁ := (spacelike_eq _ _).mp (hs _ hu₂ _ hv)
  rw [spacelike_eq]
  have h₂ := separation false (x := v) (y := point false u) hv₁.ne (point_negative hu₁).ne
  rw [twice false hu₁.ne] at h₂
  rw [h₂]
  refine div_neg_of_neg_of_pos ?_ (mul_pos_of_neg_of_neg hv₁ (point_negative hu₁))
  have h₃ : minkowski (v - point false u) (v - point false u) =
      minkowski (point false u - v) (point false u - v) := by
    simp only [minkowski, Pi.sub_apply]
    ring
  rwa [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
