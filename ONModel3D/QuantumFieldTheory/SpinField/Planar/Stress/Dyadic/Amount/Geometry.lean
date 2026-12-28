module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Footprint

/-!
# Geometric separation of selected and missing reports

Any report meeting the middle box belongs to the cutoff of its center.
A selected tuple has diameter at most one width. At a far root it is
therefore supported entirely outside the middle box of the marker.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample}
    {i j k : Label} {x : Site}

theorem channel_support (ν : Grid.Law) (r : ℕ) (ω : Sample) (j : Label)
    (b : Option Posterior.Axis) (a : Fin 2) :
    DependsOn (W.channel ν r N.k (N.length j.1) ω.1 (N.height ω j)
      (N.point ω j) b a) (N.footprint r ω j : Set Site) := by
  intro σ τ he
  unfold Grid.Window.channel Signal.field
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h : x ∈ N.footprint r ω j
  · rw [he x h]
  have hw : W.weight ν N.k (N.length j.1) ω.1 (N.height ω j) (N.point ω j) b x = 0 :=
    Classical.byContradiction fun hh =>
      h (N.mem_footprint.mpr ⟨hx,W.weight_support N.hk (N.length_four _) hh⟩)
  rw [hw,zero_mul,zero_mul]

theorem row_support (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Label)
    (S : Finset Label) (i j : ↥S) :
    let T := N.row W ν r ω k S i
    (∀ a, DependsOn (T.signal (j,a)) (N.footprint r ω j : Set Site)) ∧
      (∀ b a, DependsOn (T.velocity j b a) (N.footprint r ω j : Set Site)) := by
  refine ⟨fun a => N.channel_support W ν r ω j none a, ?_⟩
  intro b a σ τ h
  exact congrArg (fun t : ℝ => N.factor k j b • t)
    (N.channel_support W ν r ω j (some b) a h)

theorem footprint_inside (h : radius (N.point ω j - N.point ω i) ≤ N.width) :
    (N.footprint r ω j : Set Site) ⊆ N.region ω i 3 := by
  intro x hx
  rw [N.mem_region]
  have hw := (N.mem_footprint.mp hx).2
  have ht := (Scaling.Collision.norm_le_radius _).trans h
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (Grid.embed x) (N.point ω j)
    (embed (N.anchor ω i))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (N.point ω j) (N.point ω i)
    (embed (N.anchor ω i))
  linarith [N.point_anchor ω i,N.covers j.1,N.width_four]

theorem footprint_self (r : ℕ) (ω : Sample) (i : Label) :
    (N.footprint r ω i : Set Site) ⊆ N.region ω i 3 := by
  apply N.footprint_inside
  rw [sub_self,show radius (0 : Point 2) = 0 by simp [radius]]
  linarith [N.width_four]

theorem meets_bound (hx : x ∈ N.footprint r ω j) (hc : x ∈ N.region ω i 40) :
    ‖N.point ω j - N.point ω i‖ ≤ 42 * N.width := by
  rw [N.mem_region] at hc
  have hw := (N.mem_footprint.mp hx).2
  rw [norm_sub_rev] at hw
  have ha := N.point_anchor ω i
  rw [norm_sub_rev] at ha
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (N.point ω j) (Grid.embed x) (N.point ω i)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (Grid.embed x) (embed (N.anchor ω i))
    (N.point ω i)
  linarith [N.covers j.1,N.width_four]

theorem meets_cut (hx : x ∈ N.footprint r ω j) (hc : x ∈ N.region ω i 40) :
    j ∈ N.cut ω i := by
  apply N.mem_cut.mpr
  refine (Scaling.Collision.Ring.radius_le_two_norm _).trans ?_
  linarith [N.meets_bound hx hc, N.width_four]

theorem omitted_outside (hj : j ∉ N.cut ω i) :
    (N.footprint r ω j : Set Site) ⊆ (N.region ω i 40)ᶜ :=
  fun _ hx hc => hj (N.meets_cut hx hc)

theorem footprint_outside (hi : i ∉ N.cut ω k)
    (h : radius (N.point ω j - N.point ω i) ≤ N.width) :
    (N.footprint r ω j : Set Site) ⊆ (N.region ω k 40)ᶜ := by
  intro x hx hc
  apply hi
  apply N.mem_cut.mpr
  refine (Scaling.Collision.Ring.radius_le_two_norm _).trans ?_
  have ht := (Scaling.Collision.norm_le_radius _).trans h
  rw [norm_sub_rev] at ht
  linarith [N.meets_bound hx hc,N.width_four,
    norm_sub_le_norm_sub_add_norm_sub (N.point ω i) (N.point ω j) (N.point ω k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
