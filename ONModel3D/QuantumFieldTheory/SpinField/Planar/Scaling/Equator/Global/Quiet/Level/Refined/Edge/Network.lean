module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Definition
public import UniqueCFT.Entropy.Isolated.Open
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Normalize

/-! Extend bounded-window covariance to all open sets by exhaustion, keeping the same implementing unitary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

open UniqueCFT.Geometry.Wedge (conjugate_le conjugate_inv Motion)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.Pulse (planeNet_monotone)

def fare (G : Ground H) (P Q Z : Set ℂ) : ℝ≥0∞ :=
  chargeAt G.vacuum (planeNet G.net P) (planeNet G.net Q) (planeNet G.net Z)

theorem exhaustion {f : ℂ → ℂ} (hf : Continuous f) (h : PlanarMap G.vacuum
    (planeNet G.net) (planeNet G.net) f) :
    ∃ u : Motion H, u G.vacuum = G.vacuum ∧ ∀ A : Set ℂ, IsOpen A →
      planeNet G.net (f ⁻¹' A) = conjugate u (planeNet G.net A) := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨u,hu,fun A ho => ?_⟩
  let D (n : ℕ) := A ∩ ball (0:ℂ) n
  have hm : Monotone D := fun _ _ hl =>
    inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr hl))
  have hh (n) : IsOpen (D n) := ho.inter isOpen_ball
  have ha : A = ⋃ n, D n := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.mpr ⟨n,hz,mem_ball_zero_iff.mpr hn⟩
  have hd (n) := he (D n) (hh n) (isBounded_ball.subset inter_subset_right)
  refine le_antisymm ?_ (conjugate_le.mpr ?_)
  · conv_lhs => rw [ha,preimage_iUnion]
    refine planeNet_openLimit _ _ (fun i j hij => preimage_mono (hm hij))
      (fun n => (hh n).preimage hf) _ fun n => ?_
    rw [hd]
    exact UniqueCFT.Geometry.Wedge.conjugate_mono _ (planeNet_monotone _ inter_subset_left)
  · conv_lhs => rw [ha]
    refine planeNet_openLimit _ D hm hh _ fun n => conjugate_le.mp ?_
    rw [← hd]
    exact planeNet_monotone _ (preimage_mono inter_subset_left)

def Moves (G : Ground H) (f : ℂ → ℂ) : Prop :=
  ∀ {P Q Z : Set ℂ}, IsOpen P → IsOpen Q → IsOpen Z →
    fare G P Q Z = fare G (f ⁻¹' P) (f ⁻¹' Q) (f ⁻¹' Z)

theorem moves_of_map (hΩ : ‖G.vacuum‖ = 1) {f : ℂ → ℂ} (hf : Continuous f)
    (h : PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) f) : Moves G f := by
  obtain ⟨u,hu,he⟩ := exhaustion hf h
  intro P Q Z hp hq hz
  rw [fare,fare,he P hp,he Q hq,he Z hz,chargeAt_fixed u hΩ hu]

theorem moves_flip (hG : Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hp : IsOpen P) (hq : IsOpen Q) (hz : IsOpen Z) (hp₀ : 0 ∉ P) (hq₀ : 0 ∉ Q)
    (hz₀ : 0 ∉ Z) :
    fare G P Q Z = fare G (Corner.flip ⁻¹' P) (Corner.flip ⁻¹' Q) (Corner.flip ⁻¹' Z) := by
  obtain ⟨m,hm⟩ := hG 0 1 one_pos
  have hv : (mirror m).act G.vacuum = G.vacuum := modularConjugation_vacuum m.1 m.2
  have hi (A : Set ℂ) (ho : IsOpen A) (hn : 0 ∉ A) :
      (mirror m).image (planeNet G.net A) = planeNet G.net (Corner.flip ⁻¹' A) := by
    rw [hm A ho hn]
    congr 1
    have he : circle 0 1 = Corner.flip := by funext z; simp [circle]
    rw [he]
    exact congrFun (show Function.Involutive Corner.flip from flip_twice).image_eq_preimage_symm A
  rw [fare,fare,← (mirror m).charge_eq hΩ,hv,hi _ hp hp₀,hi _ hq hq₀,hi _ hz hz₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
end

/-! Vacuum covariance under a similarity followed by inversion, applied to arbitrary open conditions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

structure Network (G : Ground H) : Prop where
  unit : ‖G.vacuum‖ = 1
  circles : Circles G
  rigid : PlanarRigid G.vacuum (planeNet G.net)
  scale : ∀ s : ℝ, 0 < s → PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun z => s • z)

def shift (u : Circle) (s : ℝ) (p z : ℂ) := s • rotation u z + p

theorem shift_continuous (u : Circle) (s : ℝ) (p : ℂ) : Continuous (shift u s p) :=
  ((continuous_const (y := s)).smul (rotation u).continuous).add continuous_const

theorem Network.move (N : Network G) (u : Circle) {s : ℝ} (hs : 0 < s) (p : ℂ) :
    Moves G (shift u s p) := by
  have h₁ : PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun z => z+p) := by
    simpa only [rotation_apply,Circle.coe_one,one_mul,sub_neg_eq_add] using N.rigid 1 (-p)
  have h₂ : Moves G (Corner.Chart.placePlane s u) := moves_of_map N.unit (Corner.Chart.continuous_placePlane s u)
    (Corner.Chart.placePlane_map hs N.rigid (N.scale s hs) u)
  intro P Q Z hp hq hz
  have ht : Continuous (fun z : ℂ => z+p) := continuous_id.add continuous_const
  exact (moves_of_map N.unit ht h₁ hp hq hz).trans (h₂ (hp.preimage ht) (hq.preimage ht)
    (hz.preimage ht))

theorem Network.invert (N : Network G) {D A B : Set ℂ}
    (u : Changes D A B P Q Z) (hD : 0 ∉ D) (hA : 0 ∉ A) (hB : 0 ∉ B) :
    Changes (Corner.flip ⁻¹' D) (Corner.flip ⁻¹' A) (Corner.flip ⁻¹' B)
      (Corner.flip ⁻¹' P) (Corner.flip ⁻¹' Q) (Corner.flip ⁻¹' Z) ∧
    fare G P Q Z = fare G (Corner.flip ⁻¹' P) (Corner.flip ⁻¹' Q) (Corner.flip ⁻¹' Z) := by
  have hq : 0 ∉ Q := fun h => (u.extra ⟨h,hD⟩).elim hA hB
  have hp : 0 ∉ P := fun h => hq (u.mono h)
  have hz : 0 ∉ Z := fun h => hB (u.probe h)
  exact ⟨Corner.Chart.pull _ u (isOpen_flip u.first hp) (isOpen_flip u.second hq)
    (isOpen_flip u.test hz),moves_flip N.circles N.unit u.first u.second u.test hp hq hz⟩

theorem flip_above : Corner.flip ⁻¹' above 0 = above 0 := by
  ext z
  by_cases hz : z = 0
  · simp [hz,above,Corner.flip_zero]
  change 0 < (Corner.flip z).im ↔ 0 < z.im
  rw [flip_eq,Complex.smul_im,smul_eq_mul,mul_pos_iff_of_pos_left (inv_pos.mpr
    (sq_pos_of_pos (norm_pos_iff.mpr hz)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
