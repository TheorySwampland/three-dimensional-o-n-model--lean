module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Invert

/-! Covariance of the real neutral kernel under positive dilations
and under inversion at every separated configuration off the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Finset Filter
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Smooth (Available neutral kernel Region separated positions sites)
open scoped Classical Topology ContDiff

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)
    (ha : Available s) (h : Vertex.Joint Q) (I : Fin q → Fin r)

local notation "b" => (width m:ℝ)
local notation "g" => neutralKernel a M p w I

def invertedRow (x : Region q) : Region q := fun j => inversion (positions x j.1) j.2

theorem positions_inverted (x : Region q) :
    positions (invertedRow x) = inversion ∘ positions x := rfl

theorem inverted_separated {x : Region q} (hx : x ∈ separated q) :
    invertedRow x ∈ separated q :=
  Current.SpinOne.inversion_injective.comp hx

include ha h in
theorem small_moment {x : Region q} (hx : x ∈ separated q) :
    ∃ ε > (0:ℝ), ∀ R : Spacing, R.val < ε →
      g x = insertionMoment v.system h (fun i => s.vector (I i)) (positions x) R := by
  have h₁ : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i j, i ≠ j → d < radius (positions x i - positions x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ he => (he hij).elim
    have hx' : Function.Injective (positions x) := hx
    exact (eventually_lt_nhds (Stress.Geometry.radius_pos (sub_ne_zero.mpr (hx'.ne hij)))).mono
      fun _ h _ => h
  have h₂ := (h₁.and (eventually_lt_nhds zero_lt_one)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨d,⟨hd,h₃⟩,hpos⟩ := (h₂.and self_mem_nhdsWithin).exists
  refine ⟨d/2,half_pos hpos,fun R hR => ?_⟩
  have hlt : R.val+R.val < d := by linarith
  exact neutral_moment a M p w ha h I (hlt.trans h₃).le hx
    fun i j h => hlt.trans (hd i j h)

include ha h in
theorem neutral_scale {x : Region q} (hx : x ∈ separated q) {t : ℝ} (ht : 0 < t) :
    t^(3*q) * g (t • x) = g x := by
  obtain ⟨ε,hε,h₁⟩ := small_moment a M p w ha h I hx
  obtain ⟨δ,hδ,h₂⟩ := small_moment a M p w ha h I (separated_smul hx ht.ne')
  let T : Spacing := ⟨t,ht⟩
  let R : Spacing := ⟨min ε (δ/t)/2,half_pos (lt_min hε (div_pos hδ ht))⟩
  have hR : R.val < min ε (δ/t) := half_lt_self (lt_min hε (div_pos hδ ht))
  have hS : (Dilation.mesh T R).val < δ := (lt_div_iff₀' ht).mp (lt_min_iff.mp hR).2
  rw [h₁ R (lt_min_iff.mp hR).1,h₂ (Dilation.mesh T R) hS]
  exact insertionMoment_scale v.system h (fun i => s.vector (I i)) (positions x) T R

include ha h in
theorem neutral_inversion {x : Region q} (hx : x ∈ separated q) (h₀ : ∀ i, positions x i ≠ 0) :
    g (invertedRow x) = (∏ i, radius (positions x i)^6) * g x := by
  obtain ⟨ε,hε,h₁⟩ := small_moment a M p w ha h I hx
  obtain ⟨δ,hδ,h₂⟩ := small_moment a M p w ha h I (inverted_separated hx)
  obtain ⟨R,hR,hu,hu'⟩ := exists_openings (x := positions x) hx h₀ (lt_min hε hδ)
  rw [h₁ R (lt_min_iff.mp hR).1,h₂ R (lt_min_iff.mp hR).2,positions_inverted]
  exact inversion_moment v.system h v.orthogonal (z := fun i => s.vector (I i))
    (fun i => s.mode (I i)) (fun i => s.primary (I i)) h₀ hu hu'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
