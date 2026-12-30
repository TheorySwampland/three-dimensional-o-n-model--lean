module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Quadratic
public import UniqueCFT.Entropy.Contact.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Restrict a display to its spherical neighborhood before moving
to the chord chart. No comparison of the full frames across the
omitted point of the sphere is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set Biarc
open Strong.Opening (frameCharge separate_frame)
open Refined.Cell (Seam)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (conjugate conjugate_commutant)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {G : Ground H} {ξ : ℝ → H} {M : Set ℂ → VonNeumannAlgebra H}
    {D F X Y Z : Set ℂ} {a l w c d : ℝ} {f g : Frame}

local notation "𝓜" => planeNet G.net

theorem narrow_frame (m : Seamless 𝓜) (hx : ‖x‖ = 1) (ho : IsOpen X) (hf : IsOpen F)
    (hd : IsOpen D) (hs : Seam 𝓜 (frontier D)) (hi : D ⊆ F)
    (hy : Disjoint X Y) (hz : Y ⊆ D) :
    frameCharge x 𝓜 X F Y ≤ frameCharge x 𝓜 X D Y := by
  have ht : 𝓜 (X ∩ F) ≤ join (𝓜 (X ∩ D)) (𝓜 D).commutant := by
    have hh := separate_frame m (ho.inter hf) hd hs
    rwa [inter_assoc,inter_eq_self_of_subset_right hi] at hh
  have hp := m.planar.locality hy
  refine chargeAt_le_of_interval hx (m.planar.isotone (inter_subset_inter_right _ hi))
    (join_le.mpr ⟨ht,(anti (m.planar.isotone hi)).trans (le_join_right _ _)⟩)
    (hp.mono (m.planar.isotone inter_subset_left) le_rfl) ?_
  exact (hp.mono (m.planar.isotone inter_subset_left) le_rfl).join_left
    (show Apart (𝓜 D).commutant (𝓜 Y) from anti (m.planar.isotone hz))

theorem disk_seam (m : Seamless M) (hf : -(3/4:ℝ) ≤ f.base 0) (hl : l ∈ Ioc (0:ℝ) (1/100)) :
    Seam M (frontier (f.disk l)) := by
  let k := 1-l^2/2
  have hk : 0 < f.base 0 + k := by
    unfold k
    linarith only [hf,pow_le_pow_left₀ hl.1.le hl.2 2]
  refine (quadratic_seam m hk.ne' (-4*f.base 1) (-4*f.base 2)
    (4*k-4*f.base 0)).mono m ?_ isClosed_frontier
  intro z hz
  have he : ‖stereo z - f.base‖ = l :=
    frontier_lt_subset_eq ((stereo_continuous.sub continuous_const).norm) continuous_const hz
  have h := chord f.norm_base (stereo_unit z)
  rw [he,stereo_inner] at h
  have hi := (div_eq_iff (by positivity : 4+‖z‖^2 ≠ 0)).mp (show
    (f.base 0*(4-‖z‖^2)+f.base 1*(4*z.re)+f.base 2*(4*z.im))/(4+‖z‖^2) = k by
    unfold k
    linarith only [h])
  change (f.base 0+k)*‖z‖^2 + (-4*f.base 1)*z.re + (-4*f.base 2)*z.im +
    (4*k-4*f.base 0) = 0
  linear_combination -hi

theorem disk_mono (f : Frame) {r R : ℝ} (h : r ≤ R) : f.disk r ⊆ f.disk R :=
  fun z hz => lt_of_lt_of_le (show ‖stereo z - f.base‖ < r from hz) h

theorem move_disk (e : Frame.Move G ξ f g) (hl : l ≤ 1/100) :
    e.send '' f.disk l = g.disk l := by
  refine Subset.antisymm (image_subset_iff.mpr fun z hz => ?_) fun z hz => ?_
  · change ‖stereo (e.send z) - g.base‖ < l
    rw [e.distance (disk_mono f hl hz)]
    exact hz
  have hm := disk_mono g hl hz
  refine ⟨e.back z,?_,e.right hm⟩
  change ‖stereo (e.symm.send z) - f.base‖ < l
  rw [e.symm.distance hm]
  exact hz

theorem move_arc (e : Frame.Move G ξ f g) (hl : l ≤ 1/100) :
    e.send '' (arc f a ∩ f.disk l) = arc g a ∩ g.disk l := by
  rw [← move_disk e hl]
  ext z
  constructor
  · rintro ⟨u,⟨hu,hv⟩,rfl⟩
    refine ⟨?_,u,hv,rfl⟩
    change 0 < g.score a (stereo (e.send u))
    rw [e.score (disk_mono f hl hv)]
    exact hu
  rintro ⟨hz,u,hu,rfl⟩
  change 0 < g.score a (stereo (e.send u)) at hz
  rw [e.score (disk_mono f hl hu)] at hz
  exact ⟨u,⟨hz,hu⟩,rfl⟩

theorem Display.move (h : Display f a l w F Y)
    (m : Seamless 𝓜) (hx : ‖x‖ = 1) (e : Frame.Move G ξ f g) (he : e.unitary x = x)
    (hl : l ∈ Ioc (0:ℝ) (1/100)) (hg : -(3/4:ℝ) ≤ g.base 0) :
    ∃ Z, Display g a l w (g.disk l) Z ∧
      frameCharge x 𝓜 (arc f a) F Y ≤ frameCharge x 𝓜 (arc g a) (g.disk l) Z := by
  have hY : Y ⊆ f.disk l := h.localizes.trans (disk_mono f (by linarith only [hl.1]))
  have hy := hY.trans (disk_mono f hl.2)
  refine ⟨e.send '' Y,⟨hg,g.disk_open _,Subset.rfl,e.opened h.opened hy,?_,?_⟩,?_⟩
  · rw [← move_disk e (show l/1000000 ≤ 1/100 by linarith only [hl.2])]
    exact image_mono h.localizes
  · rintro _ ⟨z,hz,rfl⟩
    rw [e.score (hy hz)]
    exact h.edge z hz
  refine (narrow_frame m hx (arc_open f _) h.frame (f.disk_open l)
    (disk_seam m h.anchor hl) h.room h.disjoint hY).trans ?_
  have h₁ := e.image ((arc_open f a).inter (f.disk_open l))
    (inter_subset_right.trans (disk_mono f hl.2))
  have h₂ := e.image (f.disk_open l) (disk_mono f hl.2)
  rw [move_arc e hl.2] at h₁
  rw [move_disk e hl.2] at h₂
  rw [frameCharge,frameCharge,← chargeAt_conjugate e.unitary hx,he,
    conjugate_join,← conjugate_commutant,h₁,h₂,e.image h.opened hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
