module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Radial

/-! Six relative commutant identities for the two disks of the
latitude ring. The exceptional set depends neither on the scale nor
on the angular partition of the ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time Filter
open Physical (thickness hull core Nested)

variable {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {κ s : ℝ}

open UniqueCFT.Entropy.Sweep (PlanarMap magnify)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant conjugate_inv)
open scoped Pointwise

variable {Ω : H}

structure Caps (M : Set ℂ → VonNeumannAlgebra H) (κ : ℝ) : Prop where
  core_in : InteriorExact M (envelope κ) (core κ)
  hull_in : InteriorExact M (envelope κ) (hull κ)
  hull_out : ExteriorExact M (envelope κ) (hull κ)
  shell_in : InteriorExact M (envelope κ) (shell κ)
  shell_out : ExteriorExact M (envelope κ) (shell κ)
  annulus : InteriorExact M (hull κ) (core κ)

variable [TopologicalSpace.SeparableSpace H]

theorem countable_shell (q : Lower.Source G τ V) :
    {κ ∈ Ioo (1:ℝ) 2 | ¬ InteriorExact (planeNet G.net) (hull κ) (core κ)}.Countable := by
  have hc := countable_reverse (D := shell) q
    (fun _ _ => isBounded_ball.subset sdiff_subset) (fun _ _ => shell_open _)
    (fun _ hκ => shell_nonempty hκ) (fun _ hs _ hκ => shell_strict hs hκ)
  have w : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  refine hc.mono ?_
  rintro κ ⟨hκ,he⟩
  exact ⟨hκ,fun h => he (interior_exact w (disk w 0 (Physical.hull_pos hκ)) isOpen_ball
    (disk w 0 (Physical.core_pos hκ)) h)⟩

theorem countable_caps (q : Lower.Source G τ V) (hm : Dilates G) :
    {κ ∈ Ioo (1:ℝ) 2 | ¬ ∀ s : ℝ, 0 < s →
      Caps (placed (planeNet G.net) s) κ}.Countable := by
  have h₁ := countable_core q hm
  have h₂ := Family.disk.exception q hm
  have h₃ := Family.disk.outer_exception q hm (fun _ hκ => ⟨0,mem_ball_self (Physical.hull_pos hκ)⟩)
  have h₄ := Family.shell.exception q hm
  have h₅ := Family.shell.outer_exception q hm (fun _ hκ => shell_nonempty hκ)
  have h₆ := countable_shell q
  refine (h₁.union (h₂.union (h₃.union (h₄.union (h₅.union h₆))))).mono ?_
  rintro κ ⟨hκ,he⟩
  by_contra hn
  simp only [mem_union,not_or] at hn
  apply he
  intro s hs
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply (interior_scaled hs (hm s hs) isOpen_ball isBounded_ball isOpen_ball isBounded_ball).mpr
    exact by_contra fun h => hn.1 ⟨hκ,h⟩
  · exact (by_contra fun h => hn.2.1 ⟨hκ,h⟩ :
      ∀ t : ℝ, 0 < t → InteriorExact (placed (planeNet G.net) t) (envelope κ) (hull κ)) s hs
  · exact (by_contra fun h => hn.2.2.1 ⟨hκ,h⟩ :
      ∀ t : ℝ, 0 < t → ExteriorExact (placed (planeNet G.net) t) (envelope κ) (hull κ)) s hs
  · exact (by_contra fun h => hn.2.2.2.1 ⟨hκ,h⟩ :
      ∀ t : ℝ, 0 < t → InteriorExact (placed (planeNet G.net) t) (envelope κ) (shell κ)) s hs
  · exact (by_contra fun h => hn.2.2.2.2.1 ⟨hκ,h⟩ :
      ∀ t : ℝ, 0 < t → ExteriorExact (placed (planeNet G.net) t) (envelope κ) (shell κ)) s hs
  · apply (interior_scaled hs (hm s hs) isOpen_ball isBounded_ball isOpen_ball isBounded_ball).mpr
    exact by_contra fun h => hn.2.2.2.2.2 ⟨hκ,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
