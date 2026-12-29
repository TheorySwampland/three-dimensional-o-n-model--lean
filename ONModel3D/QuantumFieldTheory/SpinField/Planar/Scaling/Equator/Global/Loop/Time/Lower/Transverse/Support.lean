module

public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Entropy.Notch.Level
public import UniqueCFT.Entropy.WordTransport

/-! Compact spacetime supports commute at spacelike separation and have separating vacuum. -/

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

def Supported (G : Ground H) (C : Set Point) (A : H →L[ℂ] H) : Prop :=
  ∀ U, IsOpen U → C ⊆ U → A ∈ G.net.alg U

theorem space_open : IsOpen {p : Point × Point | spacelike p.1 p.2} := by
  unfold spacelike
  apply isOpen_lt continuous_const
  fun_prop

theorem space_tube (hC : IsCompact C) (hD : IsCompact D)
    (h : ∀ p ∈ C, ∀ q ∈ D, spacelike p q) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ C ⊆ U ∧ D ⊆ V ∧
      ∀ p ∈ U, ∀ q ∈ V, spacelike p q := by
  have hi : C ×ˢ D ⊆ {p : Point × Point | spacelike p.1 p.2} :=
    fun _ hp => h _ hp.1 _ hp.2
  obtain ⟨U,V,hu,hv,hc,hd,hh⟩ := generalized_tube_lemma hC hD space_open hi
  exact ⟨U,V,hu,hv,hc,hd,fun p hp q hq => hh (show (p,q) ∈ U ×ˢ V from ⟨hp,hq⟩)⟩

theorem Supported.commute (hA : Supported G C A) (hB : Supported G D B)
    (hC : IsCompact C) (hD : IsCompact D) (h : ∀ p ∈ C, ∀ q ∈ D, spacelike p q) :
    A*B = B*A := by
  obtain ⟨U,V,hu,hv,hc,hd,hh⟩ := space_tube hC hD h
  exact VonNeumannAlgebra.mem_commutant_iff.mp
    (G.locality U V hu hv hh (hB V hv hd)) A (hA U hu hc)

theorem space_far (hC : IsCompact C) : ∃ p, ∀ q ∈ C, spacelike p q := by
  obtain ⟨a,ha⟩ := (hC.image continuous_fst).bddAbove
  obtain ⟨b,hb⟩ := (hC.image (continuous_snd.comp continuous_snd)).bddAbove
  refine ⟨(max a b+1,0,max a b+1), fun q hq => ?_⟩
  have h₁ : q.1 ≤ a := ha (mem_image_of_mem _ hq)
  have h₂ : q.2.2 ≤ b := hb (mem_image_of_mem _ hq)
  refine add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ?_) (sub_pos.mpr ?_)) (sq_nonneg _)
  · exact (h₁.trans (le_max_left a b)).trans_lt (lt_add_one _)
  · exact (h₂.trans (le_max_right a b)).trans_lt (lt_add_one _)

theorem Supported.ext (hA : Supported G C A) (hB : Supported G D B)
    (hC : IsCompact C) (hD : IsCompact D) (he : A G.vacuum = B G.vacuum) : A = B := by
  obtain ⟨p,hp⟩ := space_far (hC.union hD)
  obtain ⟨U,V,hu,hv,hc,hd,hh⟩ := space_tube (isCompact_singleton (x := p)) (hC.union hD)
    (fun _ h => (mem_singleton_iff.mp h).symm ▸ hp)
  have hc' : UniqueCFT.Entropy.PulseWord.Algebra.Cyclic (G.net.alg U) G.vacuum :=
    G.cyclic U hu ⟨p,hc (mem_singleton p)⟩
  have ha := G.locality U V hu hv hh
  exact hc'.ext (ha (hA V hv (subset_union_left.trans hd)))
    (ha (hB V hv (subset_union_right.trans hd))) (fun _ _ => by rw [he])

theorem Supported.act {T : Translation H} (hA : Supported G C A)
    (hT : T.Covariant G.net.alg) (p : Point) :
    Supported G ((· + p) '' C) (T.act p A) :=
  fun U hu h => (hT p U A).mp (hA _ (isOpen_shifted hu p)
    (fun _ hx => h (mem_image_of_mem _ hx)))

theorem Supported.move (hA : Supported G C A) {m : Motion H} {f : Point → Point}
    (hf : Continuous f)
    (hm : ∀ U, IsOpen U → conjugate m (G.net.alg U) = G.net.alg (f '' U)) :
    Supported G (f '' C) (m.conjStarAlgEquiv A) := by
  intro U hu h
  have hv := hu.preimage hf
  apply G.net.mono (image_preimage_subset f U)
  rw [← hm _ hv,mem_conjugate,StarAlgEquiv.symm_apply_apply]
  exact hA _ hv (image_subset_iff.mp h)

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
