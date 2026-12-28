module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Profile

/-! Construct the normalized limiting trajectory before a visit is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor coeff_taylor letter counts)
open scoped Classical Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : Type*} {l : Filter σ} {b : Basis ι ℝ X}
    {u : ℤ → Reference.Expansion σ A X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}


open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base σ V (E →L[ℝ] ℝ)}
    {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {D : Detector A X} {n : σ → ℕ}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {q : Letters A} {c : ℕ} {K : Channel c A}
    {a : σ → ℝ} {y : σ → X} {τ : σ → Finset Site}

open Reference.Action (Series)
open Reference.Substitution (scalar)

open Action.Series (embed lift backward)

variable {u₀ : E →L[ℝ] ℝ}

variable {R : Transform V E} {L : Transform V (E →L[ℝ] ℝ)}
    {H : FormalMultilinearSeries ℝ V V}

variable {m : Action.Mask A E} {Γ : Site → (ι →₀ ℕ) → Module.End ℝ E}
    {π : Site → Site}

variable {r₀ : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}

open Meet.Coupling

variable {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {Z : V →L[ℝ] X}
    {ρ κ : ℝ} {G : Potential S U (first H) Z ρ κ} {Q : Reading.Sample B q}

/-- Stationary inputs for the same measured detector used on moving
visits. The ordinary backward operator fixes the constant test, while
the dual contracts after removal of its mass. -/
structure Equilibrium (Q : Reading.Sample B q) (D : Detector A X)
    (G : Potential S U (first H) Z ρ κ) (L : Transform V (E →L[ℝ] ℝ))
    (R : Transform V E) (u₀ : E →L[ℝ] ℝ) : Prop where
  split : SplitRight G
  positive : 0 < ρ
  zero : H 0 = 0
  fixed : baseline L Q.law = Q.law
  transpose : ∀ k v d x, L k v d x = d (R k v x)
  one : R 0 0 B.one = B.one
  higher : ∀ k v, R (k+1) v B.one = 0
  unit : u₀ B.one = 1
  contraction : ‖(baseline L).comp (remove B.mass u₀)‖ < 1
  detects : Separates G.anchor (feedback L Q.law) ((baseline L).comp (remove B.mass u₀))
    (B.cylinders.operator D)

variable [CompleteSpace V] [FiniteDimensional ℝ X] [CompleteSpace X]

omit [Nonempty A] in
theorem Equilibrium.reference (h : Equilibrium Q D G L R u₀) :
    ∃ r₀ P, Compare.Response atTop id (Kernel.stationary h.zero h.fixed) B.mass
        (B.cylinders.operator D) r₀ ∧
      Orbit.Motion atTop (reading V (B.cylinders.operator D)) r₀ P ∧
      Kernel.Normalized H L Q.law B.mass (B.cylinders.operator D) P := by
  refine Kernel.reference h.zero h.fixed h.split h.positive Q.law_one h.unit ?_ ?_
    h.contraction h.detects
  · intro d
    change L 0 0 d B.one = d B.one
    rw [h.transpose,h.one]
  intro k v d
  change L (k+1) v d B.one = 0
  rw [h.transpose,h.higher,map_zero]

omit [Nonempty A] in
theorem Equilibrium.normalized (h : Equilibrium Q D G L R u₀) :
    ∃ P, Kernel.Normalized H L Q.law B.mass (B.cylinders.operator D) P := by
  obtain ⟨_,P,_,_,hp⟩ := h.reference
  exact ⟨P,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
