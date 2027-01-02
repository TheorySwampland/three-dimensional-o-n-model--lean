module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Ladder
import Mathlib.Topology.Connected.Clopen

/-! The ordinary information and modular ladder for a nested
belt use only strict inclusions and cyclicity on nonempty open
sets. In particular the innermost region may be empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}

structure Gap (I E : Set ℂ) : Prop where
  inner : IsOpen I
  outer : IsOpen E
  bounded : Bornology.IsBounded E
  nonempty : E.Nonempty
  room : closure I ⊆ E

namespace Gap

variable (g : Gap I E)
include g

theorem subset : I ⊆ E := subset_closure.trans g.room

theorem available : (E \ closure I).Nonempty := by
  by_contra h
  have he : E = closure I := Subset.antisymm
    (fun z hz => by_contra fun hh => h ⟨z,hz,hh⟩) g.room
  have hc : IsClosed E := he.symm ▸ isClosed_closure
  have ht : IsClopen E := ⟨hc,g.outer⟩
  exact g.bounded.isCompact_closure.ne_univ (hc.closure_eq.trans (ht.eq_univ g.nonempty))

theorem cyclic (m : Mesh.Input M Ω) :
    Cyclic (truncateRail (M E) (M I)) Ω :=
  (m.cyclic _ (g.outer.sdiff isClosed_closure) g.available).mono
    (le_meet.mpr ⟨m.net.planar.isotone sdiff_subset,
      m.net.planar.locality (disjoint_left.mpr fun _ hz hy => hz.2 (subset_closure hy))⟩)

theorem beyond (m : Mesh.Input M Ω) : Cyclic (M E).commutant Ω := by
  have hn : (closure E)ᶜ.Nonempty :=
    ne_empty_iff_nonempty.mp (by simpa using g.bounded.isCompact_closure.ne_univ)
  exact (m.cyclic _ isClosed_closure.isOpen_compl hn).mono
    (m.net.planar.locality (disjoint_compl_left.mono_right subset_closure))

theorem finite (m : Mesh.Input M Ω) : FiniteInfo Ω (M I) (M E).commutant :=
  m.exterior I E g.inner (g.bounded.subset g.subset) g.outer g.nonempty g.room

theorem matrix (m : Mesh.Input M Ω) : Approximable (M I) :=
  m.net.planar.matrix _ g.inner (g.bounded.subset g.subset)

theorem ladder (m : Mesh.Input M Ω) (h : Gap E O) :
    Local.Ladder (M I) (M E) (M O) Ω ∧ Belt.Paid Ω (M I) (M E) (M O) :=
  ⟨⟨m.net.planar.isotone g.subset,m.net.planar.isotone h.subset,g.matrix m,h.matrix m,
    m.net.planar.matrix _ h.outer h.bounded,h.beyond m,g.cyclic m,h.cyclic m⟩,
    ⟨g.finite m,h.finite m⟩⟩

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band
end
