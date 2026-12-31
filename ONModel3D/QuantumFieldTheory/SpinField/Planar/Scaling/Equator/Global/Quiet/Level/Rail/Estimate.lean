module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Interior
import Mathlib.Tactic.Linarith

/-! A single reading costs two full exterior comparisons and a
translated interior increment. The three observations need no
joint choice of coordinates outside the measurement disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail

open Set Real Biarc Wing Bridge
open Strong.Opening (separate_frame)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {P Q X N F : Set ℂ} {f g j : Frame}
    {T R s d w b a : ℝ} {p q : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

theorem outer_cover (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (hy : Approximable (𝓜 (g.disk (2*w))).commutant)
    (hn : IsOpen N) (hi : g.disk (2*w) ⊆ F) (hl : g.lower p w b ⊆ N)
    (hu : (N ∩ g.disk (2*w)) ∪ X ⊆ g.upper p w b) :
    Tip.Covers (𝓜 N) (join (𝓜 N) (𝓜 F).commutant) (𝓜 X)
      (𝓜 (g.lower p w b)) (𝓜 (g.upper p w b)) (𝓜 (g.disk (2*w))).commutant := by
  refine ⟨hy,?_,𝓜 (N ∩ g.disk (2*w)),
    m.planar.isotone (subset_inter hl (fun _ h => h.1.1)),m.planar.isotone inter_subset_left,
    join_le.mpr ⟨separate_frame m hn (g.disk_open _) (g.disk_rim m hr _),
      (anti (m.planar.isotone hi)).trans (le_join_right ..)⟩,
    join_le.mpr ⟨m.planar.isotone (subset_union_left.trans hu),
      m.planar.isotone (subset_union_right.trans hu)⟩⟩
  rw [Apart,VonNeumannAlgebra.commutant_commutant]
  exact m.planar.isotone inter_subset_left

theorem Bracket.bound [TopologicalSpace.SeparableSpace H]
    (h : Bracket P Q X f g R s d w b p q)
    (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T))
    (hc : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hp : IsOpen P) (hq : IsOpen Q) (hx : IsOpen X)
    (h₁ : Disjoint P X) (h₂ : Disjoint P Q) (h₃ : Disjoint X Q)
    (hs : a ≤ s) (hd : 0 ≤ d) (c : ℝ) (hj : -(3/4:ℝ) ≤ j.base 0) (he : j.hand = f.hand) :
    chargeAt (ξ T) (𝓜 P) (join (𝓜 P) (𝓜 X)) (𝓜 Q) ≤
      g.fee (ξ T) 𝓜 p w b + Bridge.reading (ξ T) 𝓜 j R a c d s + g.fee (ξ T) 𝓜 q w b := by
  rcases X.eq_empty_or_nonempty with hX|hX
  · have hi : 𝓜 X ≤ 𝓜 P := m.planar.isotone (by rw [hX]; exact empty_subset _)
    rw [le_antisymm (join_le.mpr ⟨le_rfl,hi⟩) (le_join_left ..),chargeAt_self]
    exact bot_le
  obtain ⟨u⟩ := Frame.move hr hj h.anchor he
  obtain ⟨W,hw,hc'⟩ := slide_move m hr v u h.size a c
  rw [← hc' s d hs hd]
  have ht := g.disk_bounded h.visible h.width
  have hy := exterior_matrix m hc hΩ (g.disk_open _) ht (hX.mono h.disk)
  have hi : Apart (𝓜 (f.disk R)).commutant (𝓜 X) :=
    anti (m.planar.isotone (h.disk.trans h.small))
  refine Tip.three_sweeps v (m.planar.matrix _ hx (ht.subset h.disk))
    (m.planar.locality h₁) (m.planar.locality h₂) (m.planar.locality h₃)
    (m.planar.isotone (h.initial.trans inter_subset_left)) ?_ (m.planar.isotone h.mono) hw
    ((m.planar.locality (h.apart h₁)).join_left hi)
    (outer_cover m hr hy (lower_open hp _ _ _ _ _ _ _) h.small subset_union_right h.initial_cover)
    (inner_cover h m hr hp hq hd hw)
    (outer_cover m hr hy (upper_open hp hq _ _ _ _ _ _) h.small subset_union_right h.finish)
  refine join_le.mpr ⟨(separate_frame m hp (f.disk_open R) (f.disk_rim m hr R)).trans
    (join_mono (m.planar.isotone ?_) le_rfl),
    (separate_frame m hq (f.disk_open R) (f.disk_rim m hr R)).trans
      (join_mono (m.planar.isotone ?_) le_rfl)⟩
  · exact fun _ hz => .inl ⟨.inl hz.1,hz.2⟩
  exact fun _ hz => .inl ⟨.inr hz.1,hz.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail
end
