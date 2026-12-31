module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Outside
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith

/-! Choose both auxiliary circles with prescribed open margins. The
middle disk is held fixed throughout. Each of the two auxiliary
radii is chosen only once, for all participating annuli and scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius

open Set Metric Filter
open Loop.Time
open Cell (Dilates InteriorExact ExteriorExact)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {p c : ℂ} {R b i o s : ℝ}

structure Selected (M : Set ℂ → VonNeumannAlgebra H) (p c : ℂ) (R b i o : ℝ) : Prop where
  pos : 0 < i
  lower : i < b
  upper : b < o
  room : o + dist c p < R
  core : InteriorExact M (ball p R) (ball c i)
  hull : ExteriorExact M (ball p R) (ball c o)
  ring : InteriorExact M (ball c b) (ball c i)
  outer_ring : ExteriorExact M (ball p R) (ball c o \ closure (ball c b))
  belt : ExteriorExact M (ball p R) (ball c o \ closure (ball c i))

theorem Selected.placed (h : Selected (planeNet G.net) p c R b i o)
    (hd : Dilates G) (hs : 0 < s) :
    Selected (Level.placed (planeNet G.net) s) p c R b i o :=
  ⟨h.pos,h.lower,h.upper,h.room,
    (Cell.interior_scaled hs (hd s hs) isOpen_ball isBounded_ball isOpen_ball isBounded_ball).mpr h.core,
    (Cell.exterior_scaled hs (hd s hs) isOpen_ball isBounded_ball isOpen_ball isBounded_ball).mpr h.hull,
    (Cell.interior_scaled hs (hd s hs) isOpen_ball isBounded_ball isOpen_ball isBounded_ball).mpr h.ring,
    (Cell.exterior_scaled hs (hd s hs) isOpen_ball isBounded_ball
      (isOpen_ball.sdiff isClosed_closure) (isBounded_ball.subset sdiff_subset)).mpr h.outer_ring,
    (Cell.exterior_scaled hs (hd s hs) isOpen_ball isBounded_ball
      (isOpen_ball.sdiff isClosed_closure) (isBounded_ball.subset sdiff_subset)).mpr h.belt⟩

variable [TopologicalSpace.SeparableSpace H]

theorem choose (q : Lower.Source G τ V) (hd : Dilates G) {l l' u u' : ℝ}
    (hl : 0 < l) (ha : l < l') (hb : l' ≤ b) (hc : b ≤ u) (hu : u < u')
    (hm : u' + dist c p < R) :
    ∃ i ∈ Ioo l l', ∃ o ∈ Ioo u u', Selected (planeNet G.net) p c R b i o := by
  have he := (inside q hd p c R).union (inside q hd c c b)
  obtain ⟨i,hi,hi₁,hi₂⟩ := (he.dense_compl ℝ).exists_between ha
  have hx := (outside_disk q p c R).union
    ((outside_ring q hd p c R ((hl.trans ha).trans_le hb)).union
      (outside_ring q hd p c R (hl.trans hi₁)))
  obtain ⟨o,ho,ho₁,ho₂⟩ := (hx.dense_compl ℝ).exists_between hu
  have hi' : i < b := hi₂.trans_le hb
  have ho' : b < o := hc.trans_lt ho₁
  have hR : o < R - dist c p := by linarith only [ho₂,hm]
  have hI := hl.trans hi₁
  refine ⟨i,⟨hi₁,hi₂⟩,o,⟨ho₁,ho₂⟩,hI,hi',ho',by linarith only [ho₂,hm],?_,?_,?_,?_,?_⟩
  · exact by_contra fun h => hi (.inl ⟨⟨hI,hi'.trans (ho'.trans hR)⟩,h⟩)
  · exact by_contra fun h => ho (.inl ⟨⟨hI.trans (hi'.trans ho'),hR⟩,h⟩)
  · exact by_contra fun h => hi (.inr ⟨⟨hI,by rwa [dist_self,sub_zero]⟩,h⟩)
  · exact by_contra fun h => ho (.inr (.inl ⟨⟨ho',hR⟩,h⟩))
  exact by_contra fun h => ho (.inr (.inr ⟨⟨hi'.trans ho',hR⟩,h⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius
end
