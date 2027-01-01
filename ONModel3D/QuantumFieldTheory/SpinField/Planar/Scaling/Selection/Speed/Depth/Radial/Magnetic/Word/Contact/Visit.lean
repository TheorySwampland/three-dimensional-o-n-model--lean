module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Lattice

/-! Simultaneous realization of the signed physical program at
every retained tone, with the same exact gate equations used
for both visits and formal perturbations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Critical NonGaussian Network Filter MeasureTheory
open Network.Flow.Mark (Book)
open Network.Eliminate (low sampleMesh)
open Network.Diagram (Chain)
open Cut.Lattice (Covered)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {ν : Collision.State} {Q : FieldLaw 2} {z : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (b : Book κ)
    [FiniteDimensional ℝ (low Q b.base z)] (e : OrthonormalBasis κ ℝ (low Q b.base z))
    (R : Spacing) {B : ℕ} {T M C β τ s₀ ℓ : ℝ}
    {t : F.Tone}

open Meet.Weight (actual threshold)

variable {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {w J : ℕ → ℝ} {H : ℝ → ℝ}

set_option maxHeartbeats 850000 in
theorem realized (hS : IsRawField S) (hp : p ≠ 0) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (hH : Envelope H ℓ) (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hc : Common (Depth.visit ν S p Q s₀ ℓ) w J)
    (hA : 32 ≤ F.protect) (hB : F.protect^2 < (B:ℝ)) (hF : F.ratio.val = (B:ℝ))
    (hR : R.val ≤ 1) (hRA : 2 ≤ R.val * F.protect) (hb : b.hi < R.val)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hU : U ∈ 𝓝 Q)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
      Height.Effective e ν M C τ B i (Short.inner hν R b.unit b.base b.left i)
        (Short.outer hν R b.unit b.base b.right i)) :
    ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ, ∀ t : F.Tone, F.size t ≤ Meet.Weight.threshold w J n →
      ∃ u : Realization b t, u.value = reading hν b e R B F (time s₀ ℓ n) t ∧
        u.point = Short.raw hν b.unit R (time s₀ ℓ n) B (Tree.drawing t.val.val) := by
  have h₁ := Cut.Lattice.window b.left (s₀ := s₀) hw hc inf_le_left hℓ hA hB hR hRA hb (Tree.scope F)
  have hB' : 1 ≤ B := Nat.cast_pos.mp ((sq_nonneg _).trans_lt hB)
  have h₂ := Wall.visit_chains hν hS hp hℓ hβ hH hv hw hc hB' hM hC hU hE (Tree.scope F)
  have h₃ := ((Meet.Weight.separation hw hc.nonneg hc.room).2.1).bound one_pos
  filter_upwards [h₁,h₂,h₃] with n hn hu hs t ht
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs
  have hx := Tree.drawing_within hF t (ht.trans ((le_abs_self _).trans hs))
  obtain ⟨hf,hc'⟩ := hn _ (Tree.valid_tone hA hB F rfl hF t) hx
  refine realization hν b e R hF hf hc' (M := M) (C := C) (τ := τ) ?_
  intro i j hj
  have hi := hx (.inr i)
  rw [Network.Diagram.Lattice.size_last] at hi
  exact (hu _ hi.1 _ hi.2).1 j (Nat.le_of_lt_succ hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
