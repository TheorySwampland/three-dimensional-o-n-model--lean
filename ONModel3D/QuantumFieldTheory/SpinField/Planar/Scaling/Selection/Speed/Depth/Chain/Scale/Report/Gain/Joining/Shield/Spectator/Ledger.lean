module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Series

/-! For each fixed drawing it suffices to enlarge the visit window by a constant depending on that drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (actual)

variable {s : Shape} {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

open QFTInfra.Foundation (Point)
open Eliminate.Wall (channel)
open scoped Ring

theorem fixed_scope (hB : (0:ℝ) < B) (x : Data s) :
    ∃ E : ℝ, ∀ u : ℝ, 1 ≤ u → Within B (E * u) x := by
  have ht : ∀ᶠ E : ℝ in atTop, Within B E x := by
    unfold Within
    refine eventually_all.mpr fun i => ?_
    have hi := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
      (ge_mem_nhds (Diagram.positive hB x (first i)))
    exact hi.and (Real.tendsto_exp_atTop.eventually_ge_atTop _)
  obtain ⟨E,hE⟩ := eventually_atTop.mp ht
  refine ⟨max E 0,fun u hu => hE _ ?_⟩
  exact (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hu)

variable {hν : IsFreeBoundaryState betaChi ν} {D K L : ℝ}

theorem fixed_series (hB : (0:ℝ) < B)
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hc : Common (Depth.visit ν S p Q s₀ ℓ) w J)
    (hh : ∀ E : ℝ, ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ,
      ∀ {s : Shape} (x : Data s), Valid A B x → Within B (E * actual w J n) x →
        ∃ h : Fits R (time s₀ ℓ n) A B x, Series hν e F G h K L D q)
    {x : Data s} (hx : Valid A B x) :
    ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ, ∃ h : Fits R (time s₀ ℓ n) A B x,
      Series hν e F G h K L D q := by
  obtain ⟨E,hE⟩ := fixed_scope hB x
  filter_upwards [hh E,Wall.depth_one hw hc] with n hn ht
  exact hn x hx (hE _ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
