module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Estimate

/-! Combine the unconditioned estimate and common translation of all the legs at the same moved visit. Their bounds refer to the same normalized word before argument substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution

open Filter Reference Network Finset WordJet PowerSeries
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {X κ A : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Network.Flow.Frame κ} {b : Book κ} {m k P a : ℕ}
    {g : Filter ℕ} {N : ℕ → ℕ} {Z : ℕ → ℝ} {ε C : ℝ}
    {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X} {K : Channel a A}
    {Y : ℕ → Signal.Mark → ℕ × Finset Site}

theorem control (hC : 1 ≤ C)
    (h : Lag.Puncture.Plain g N U K Y lab F b Z ε C)
    (hs : Shift.Large g N U m lab F b ε k P) :
    ∃ D ≥ (1:ℝ), ∃ δ > (0:ℝ), ∃ L : ℕ, ∀ᶠ s in g, ∀ t : F.Tone, F.size t ≤ Z s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), L ≤ j →
      Controls m k P lab U (Profile.sample (fun i => Survey.panel K (Y i) lab) U)
        s j b t ε (exp (-1*j)) (exp (-δ*j)) := by
  obtain ⟨d₀,h₀⟩ := h k 1 P
  obtain ⟨C₁,hC₁,δ,hδ,d₁,h₁⟩ := hs
  refine ⟨max C C₁,hC.trans (le_max_left ..),δ,hδ,max d₀ d₁,?_⟩
  filter_upwards [h₀,h₁] with s ha hb t ht j hj hl u hu hp _ _ S hw
  have hx := F.size_nonneg t
  have hv : (Contact.marks b t j u).length ≤ P := by rw [Contact.marks_length]; exact hp
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp hj
  constructor
  · intro y hy
    have hz := ha t ht j (mem_Icc.mpr ⟨(Layer.later hx (le_max_left ..)).trans h₃,h₄⟩)
      ((le_max_left ..).trans hl) y hy u hu hv S hw
    rw [Nat.cast_one] at hz
    exact hz
  intro hV V hv' y hy
  refine hb t j (mem_Icc.mpr ⟨(Layer.later hx (le_max_right ..)).trans h₃,h₄⟩)
    ((le_max_right ..).trans hl) y hy u hu hv _ _ (Absolute.aligned b m hu) ?_ S V hw hv'
  intro i
  simp only [Shift.radius,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  exact hV i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution
end
