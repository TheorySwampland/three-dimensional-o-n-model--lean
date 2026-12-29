module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Null
public import UniqueCFT.Entropy.Planar.Net
public import UniqueCFT.Entropy.Pulse.Net
import Mathlib.Tactic.Linarith

/-! Every operator supported on a compact graph is central, hence scalar on the irreducible plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Transverse

open Set Filter
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Ground H} {A B : H →L[ℂ] H} {C D : Set Point}

open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse

/-- Moving a bounded support sufficiently far up makes it spacelike to a prescribed point. -/
theorem space_height (hC : IsCompact C) (p : Point) :
    ∃ t : ℝ, ∀ q ∈ (· + (t,0,t)) '' C, spacelike p q := by
  obtain ⟨a,ha⟩ := (hC.image continuous_fst).bddBelow
  obtain ⟨b,hb⟩ := (hC.image (continuous_snd.comp continuous_snd)).bddBelow
  let t := max (p.1-a) (p.2.2-b)+1
  refine ⟨t,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  have h₁ : a ≤ q.1 := ha (mem_image_of_mem _ hq)
  have h₂ : b ≤ q.2.2 := hb (mem_image_of_mem _ hq)
  refine add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg ?_ ?_) (sq_nonneg _)
  · change p.1-(q.1+t) < 0
    unfold t
    linarith only [h₁,le_max_left (p.1-a) (p.2.2-b)]
  · change p.2.2-(q.2.2+t) < 0
    unfold t
    linarith only [h₂,le_max_right (p.1-a) (p.2.2-b)]

theorem central_of_height (hC : IsCompact C)
    (h : ∀ t : ℝ, Supported G ((· + (t,0,t)) '' C) A) :
    A ∈ (G.net.alg univ).commutant := by
  have hh : G.net.alg univ ≤ Planar.dual {A} := by
    apply G.net.generate _ _ isOpen_univ
    intro p _
    obtain ⟨t,ht⟩ := space_height hC p
    have hc : IsCompact ((· + (t,0,t)) '' C) := hC.image (continuous_id.add continuous_const)
    obtain ⟨U,V,hu,hv,hp,hq,hd⟩ := space_tube (isCompact_singleton (x := p)) hc
      (fun _ hp => (mem_singleton_iff.mp hp).symm ▸ ht)
    refine ⟨U,hu,hp (mem_singleton p),?_⟩
    have ha := G.locality U V hu hv hd (h t V hv hq)
    intro B hb
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    intro D hD
    obtain rfl := mem_singleton_iff.mp hD
    exact ⟨(VonNeumannAlgebra.mem_commutant_iff.mp ha _ hb).symm,
      (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem ha) _ hb).symm⟩
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun B hb => ?_
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hh hb) A (mem_singleton A)).1.symm

variable (K : Kinematics G) {T : Translation H}

include K in
theorem Supported.central (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hA : Supported G C A) (hC : IsCompact C) (hs : Steep C) :
    A ∈ (G.net.alg univ).commutant := by
  have hr : Supported G C (realPart A) := by
    intro U hu hi
    have h := hA U hu hi
    rw [realPart_apply_coe,← Complex.coe_smul]
    exact (G.net.alg U).smul_mem (add_mem h (star_mem h)) _
  have hm : Supported G C (imaginaryPart A) := by
    intro U hu hi
    have h := hA U hu hi
    rw [imaginaryPart_apply_coe,← Complex.coe_smul]
    exact (G.net.alg U).smul_mem ((G.net.alg U).smul_mem (sub_mem h (star_mem h)) _) _
  rw [← realPart_add_I_smul_imaginaryPart A]
  exact add_mem (central_of_height hC (hr.height K hT R (realPart A).property hC hs))
    ((G.net.alg univ).commutant.smul_mem
      (central_of_height hC (hm.height K hT R (imaginaryPart A).property hC hs)) _)

include K in
theorem scalar (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    {E : Set ℂ} (hE : IsCompact E) (hs : Steep (plane '' E))
    (A : H →L[ℂ] H) (hA : ∀ W, IsOpen W → E ⊆ W → A ∈ planeNet G.net W) :
    ∃ c : ℂ, A = c • (1 : H →L[ℂ] H) := by
  have ha : Supported G (plane '' E) A := by
    intro U hu h
    exact hc (hu.preimage continuous_plane) hu (image_preimage_subset plane U)
      (hA _ (hu.preimage continuous_plane) (image_subset_iff.mp h))
  apply hi A
  have hm : planeNet G.net univ ≤ G.net.alg univ := G.net.mono (subset_univ _)
  exact anti hm (ha.central K hT R (hE.image continuous_plane) hs)

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
