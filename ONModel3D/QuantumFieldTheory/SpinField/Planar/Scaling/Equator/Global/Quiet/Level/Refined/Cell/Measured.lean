module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Sphere
public import UniqueCFT.Entropy.Isolated.Test
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! The finite partition of a circular chart is a bounded partition
for the two-sided identities. It suffices to check closure for a
geometric region before passing to its index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

variable [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ} {T : Finset ι}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Pointwise

variable {Ω : H} {s : ℝ} {G : Ground H}

theorem Resolves.exact (d : Resolves A D E) (c : Chart M A D) (h : InteriorExact M A E) :
    Parity.Exact (algebra M A D) (index A D E) := by
  rw [Parity.Exact,Parity.outside,c.full,d.algebra_eq c,d.algebra_compl c]
  rw [InteriorExact,truncateRail_eq] at h
  exact h

theorem Resolves.exact_compl (d : Resolves A D E) (c : Chart M A D) (h : ExteriorExact M A E) :
    Parity.Exact (algebra M A D) (index A D E)ᶜ := by
  rw [Parity.Exact,Parity.outside,c.full,d.algebra_compl c,compl_compl,d.algebra_eq c,UniqueCFT.Entropy.PulseWord.Algebra.cap,
    ← h,VonNeumannAlgebra.commutant_commutant]

variable [TopologicalSpace.SeparableSpace H]

theorem Chart.measured (c : Chart M A D) (hΩ : ‖Ω‖ = 1) (hn : A.Nonempty)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (M U) Ω) :
    Parity.Bounded (algebra M A D) Ω := by
  have hp := pieces c.open_base c.bounded c.opened
  refine ⟨c.partition,UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ,?_,?_⟩
  · intro S
    exact c.net.planar.spatial_test (c.net.cover 1 one_pos) hc
      (isOpen_iUnion fun i => isOpen_iUnion fun _ => hp.opened i)
      ((Bornology.isBounded_biUnion_finset S).mpr fun i _ => hp.bounded i)
  rw [Parity.outside,c.full]
  have hn' : (closure A)ᶜ.Nonempty :=
    Set.ne_empty_iff_nonempty.mp (by simpa using c.bounded.isCompact_closure.ne_univ)
  exact Modular.commutant (UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ).modular (hc A c.open_base hn)
    ((hc _ isClosed_closure.isOpen_compl hn').mono
      (c.net.planar.locality (disjoint_compl_left.mono_right subset_closure)))
    (c.net.planar.matrix _ c.open_base c.bounded)

theorem Chart.actual (c : Chart (placed (planeNet G.net) s) A D)
    (hΩ : ‖G.vacuum‖ = 1) (hn : A.Nonempty) (hs : 0 < s)
    (w : Seamless (planeNet G.net)) (h : Corner.Circles G) :
    Parity.Bounded (algebra (placed (planeNet G.net) s) A D) G.vacuum := by
  refine c.measured hΩ hn fun U ho hu => ?_
  obtain ⟨z,hz⟩ := hu.image (fun z => s • z)
  obtain ⟨r,hr,hi⟩ := isOpen_iff.mp (ho.smul₀ hs.ne') z hz
  obtain ⟨ht,_⟩ := h z r hr
  have he : Cyclic (planeNet G.net (ball z r)) G.vacuum := ht.1
  exact he.mono (w.planar.isotone hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
