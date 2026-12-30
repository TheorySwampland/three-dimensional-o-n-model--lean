module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Width
public import UniqueCFT.Entropy.Contact.Covariance
public import UniqueCFT.Entropy.Isolated.Open

/-! Transfer exact duality from a canonical chord endpoint. Bounded
open covariance suffices, since the exterior can be exhausted from
within by bounded open sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Set Metric
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open UniqueCFT.Geometry.Wedge (conjugate conjugate_le conjugate_commutant)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω : H} {A : Set ℂ} {f : ℂ → ℂ}

local notation "𝓜" => planeNet G.net

theorem dual_preimage (m : PlanarLocal 𝓜) (h : PlanarMap Ω 𝓜 𝓜 f) (hf : Continuous f)
    (ho : IsOpen A) (hb : Bornology.IsBounded A) (he : DualAt 𝓜 A) :
    DualAt 𝓜 (f ⁻¹' A) := by
  obtain ⟨u,_,hu⟩ := h
  let D (n : ℕ) := (closure A)ᶜ ∩ ball (0:ℂ) n
  have hm : Monotone D := fun _ _ hl =>
    inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr hl))
  have hd : (closure A)ᶜ = ⋃ n, D n := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.mpr ⟨n,hz,mem_ball_zero_iff.mpr hn⟩
  have hx (n) : IsOpen (D n) := isClosed_closure.isOpen_compl.inter isOpen_ball
  have hi : closure (f ⁻¹' A) ⊆ f ⁻¹' closure A :=
    closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hf)
  have hs : conjugate u (𝓜 (closure A)ᶜ) ≤ 𝓜 (closure (f ⁻¹' A))ᶜ := by
    rw [conjugate_le,hd]
    refine planeNet_openLimit _ D hm hx _ fun n => ?_
    rw [← conjugate_le,← hu _ (hx n) (isBounded_ball.subset inter_subset_right)]
    exact m.isotone fun _ hz h => hz.1 (hi h)
  refine le_antisymm ?_ (m.locality (show Disjoint (f ⁻¹' A) (closure (f ⁻¹' A))ᶜ from
    Set.disjoint_left.mpr fun _ h h' => h' (subset_closure h)))
  refine (anti hs).trans_eq ?_
  unfold DualAt at he
  rw [conjugate_commutant,he,hu _ ho hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
