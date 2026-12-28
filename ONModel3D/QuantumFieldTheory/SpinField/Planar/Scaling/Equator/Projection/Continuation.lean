module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.HalfTurn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Strip

/-!
# The double-cone test in scalar two-point data

Only ordinary spacetime windows occur in the analytic input. Their
transport is read in the quadratic form, the ordered lower kernel,
and the common top kernel. Each pair may have its own strip bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular
open ClosedSubmodule Filter Complex MeasureTheory
open ConformalFieldTheory.Ward (flow)
open scoped Real Topology InnerProductSpace

namespace Inversion

def Transport (Δ c : ℝ) (U : Set (Point 2)) : Prop :=
  ∀ f, Inside region f → ∃ w : ℝ → RealTest, w 0 = f ∧
    (∀ t, Inside region (w t)) ∧
    (∀ t, (∫ p, density Δ c (w t) p) ≤ ∫ p, density Δ c f p) ∧
    (Inside U f → ∀ᶠ t in 𝓝 (0 : ℝ), w t = flow Δ t f) ∧
    ∀ g, Inside region g → ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F Borchers.interior ∧ ContinuousOn F Borchers.strip ∧
      (∃ C : ℝ, ∀ z ∈ Borchers.strip, ‖F z‖ ≤ C) ∧
      (∀ t : ℝ, F t = ∫ p, ordered Δ c g (w t) p) ∧
      (∀ t : ℝ, (F (t + π * I)).im = 0) ∧ F (π * I) = topPair Δ c g f

end Inversion

namespace Sector

open Inversion

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : JointField 2 E (Fin 2)}
    {U : Set (Point 2)} {Δ c : ℝ} (S : Sector J region H)

omit [CompleteSpace H] in
theorem real_window {f : RealTest} (hf : Inside region f) :
    S.vector f ∈ S.space.toClosedSubmodule := by
  change S.vector f ∈ (S.space.toClosedSubmodule : Set H)
  rw [← S.full]
  exact subset_closure ⟨f, hf, rfl⟩

theorem crossing_of_transport (ht : TwoPoint J Δ c) (hk : Transport Δ c U)
    {f : RealTest} (hf : Inside region f) :
    ∃ F : ℂ → H, Bisognano.Crossing S.space F ∧ F 0 = S.vector f ∧
      (Inside U f → ∀ᶠ t : ℝ in 𝓝 0, F t = S.vector (flow Δ t f)) ∧
      ∀ g, Inside region g → ⟪S.vector g, F (π * I)⟫_ℂ = topPair Δ c g f := by
  obtain ⟨w, hw, hd, hn, he, hp⟩ := hk f hf
  let T := {g : RealTest // Inside region g}
  let b (g : T) : S.space.toClosedSubmodule.toSubmodule := ⟨S.vector g, S.real_window g.property⟩
  have hb : DenseRange b := by
    intro x
    rw [closure_subtype]
    have hr : Subtype.val '' Set.range b = windows S.vector region := by
      ext y
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g.val, g.property, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
    rw [hr, S.full]
    exact x.property
  let v (t : ℝ) := S.vector (w t)
  have hv (t : ℝ) : ‖v t‖ ≤ ‖S.vector f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖S.vector (w t)‖ ^ 2 ≤ _
    rw [← S.embed.norm_map, ← S.embed.norm_map (S.vector f), S.apply _ (hd t), S.apply _ hf,
      (ht.quadratic _ (hd t).1).2, (ht.quadratic _ hf.1).2]
    exact hn t

  have hc (g : T) : ∃ A : ℂ → ℂ, Scalar.Entry v (b g).val A ∧
      A (π * I) = topPair Δ c g.val f := by
    obtain ⟨A, ha, hcont, hbound, hl, hu, htop⟩ := hp _ g.property
    refine ⟨A, ⟨ha, hcont, hbound, ?_, hu⟩, htop⟩
    intro t
    change A t = ⟪S.vector g.val, S.vector (w t)⟫_ℂ
    rw [← S.embed.inner_map_map, S.apply _ g.property, S.apply _ (hd t), hl,
      (ht _ _ g.property.1 (hd t).1).2]
  choose A hA htop using hc
  obtain ⟨B, hB, hm⟩ := Scalar.extend (S := S.space) hb
    (fun t => S.real_window (hd t)) hv hA
  obtain ⟨F, hcross, h₀, hbot, hup⟩ := hB.crossing
  refine ⟨F, hcross, h₀.trans (congrArg S.vector hw), ?_, ?_⟩
  · intro hu
    filter_upwards [he hu] with t ht'
    exact (hbot t).trans (congrArg S.vector ht')
  · intro g hg
    have hz : (π : ℂ) * I ∈ Borchers.strip := by simpa using Inclusion.top_point 0
    exact (hup _ (S.real_window hg)).trans ((hm ⟨g, hg⟩ _ hz).trans (htop ⟨g, hg⟩))

/-- Both analytic inputs for the single-axis criterion follow from
the same scalar windows, with no reference to a modular operator in
the spacetime hypothesis. -/
theorem of_transport (ht : TwoPoint J Δ c) (hk : Transport Δ c U) (hu : U ⊆ region) :
    S.Continues Δ U ∧ S.HalfTurn Δ c := by
  constructor
  · intro f hf
    obtain ⟨F, hc, _, hl, _⟩ := S.crossing_of_transport ht hk (f := f) ⟨hf.1, hf.2.trans hu⟩
    refine ⟨F, hc.hol, hc.cont, hc.bound, ?_, ?_, ?_⟩
    · intro t
      rw [S.full]
      exact hc.lower t
    · intro t g hg
      exact mem_symplComp_iff.mp (hc.upper t) _ (S.real_window hg)
    · filter_upwards [hl hf] with t ht' g _
      rw [ht']
  · intro f hf _
    obtain ⟨F, hc, h₀, _, hu'⟩ := S.crossing_of_transport ht hk hf
    exact ⟨F, hc, h₀, hu'⟩

end Sector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
