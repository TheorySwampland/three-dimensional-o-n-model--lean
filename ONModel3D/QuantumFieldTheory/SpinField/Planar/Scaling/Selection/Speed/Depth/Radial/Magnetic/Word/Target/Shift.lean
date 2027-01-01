module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Visit

/-! Use the full common visit for a fixed restart lag, preserving the original threshold and depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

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
theorem shifted (s : ℕ) (hS : IsRawField S) (hp : p ≠ 0) (hℓ : 0 < ℓ) (hβ : 0 < β)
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
      ∃ u : Contact.Realization b t, u.value = Contact.reading hν b e R B F (time s₀ ℓ (n+s)) t ∧
        u.point = Short.raw hν b.unit R (time s₀ ℓ (n+s)) B (Tree.drawing t.val.val) := by
  let t₀ := s₀ + (s:ℝ)*ℓ
  have ht (n : ℕ) : time t₀ ℓ n = time s₀ ℓ (n+s) := by simp [time,t₀]; ring
  have hmove : Tendsto (fun n => n+s) (Depth.visit ν S p Q s₀ ℓ) (Depth.visit ν S p Q s₀ ℓ) := by
    apply hc.moves hw (L := s)
    filter_upwards [Magnetic.Word.Wall.depth_one hw hc] with n hn
    rw [show Nat.dist n (n+s) = s by unfold Nat.dist; omega]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hn
  have hcell : ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ, Depth.cell ν S p U t₀ ℓ n := by
    filter_upwards [hmove.eventually (Depth.visits hν hS hp hℓ hβ hH hv hU)] with n hn
    unfold Depth.cell good
    rw [ht]
    exact hn
  have h₁ := Cut.Lattice.window b.left (s₀ := t₀) hw hc inf_le_left hℓ hA hB hR hRA hb (Tree.scope F)
  have hB' : 1 ≤ B := Nat.cast_pos.mp ((sq_nonneg _).trans_lt hB)
  have h₂ := Magnetic.Word.Wall.chains hw hc inf_le_left hℓ hB' hM hC hcell hE (Tree.scope F)
  have h₃ := ((Meet.Weight.separation hw hc.nonneg hc.room).2.1).bound one_pos
  filter_upwards [h₁,h₂,h₃] with n hn hu hs t ht'
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs
  have hx := Tree.drawing_within hF t (ht'.trans ((le_abs_self _).trans hs))
  obtain ⟨hf,hc'⟩ := hn _ (Tree.valid_tone hA hB F rfl hF t) hx
  rw [← ht n]
  refine Contact.realization hν b e R hF hf hc' (M := M) (C := C) (τ := τ) ?_
  intro i j hj
  have hi := hx (.inr i)
  rw [Network.Diagram.Lattice.size_last] at hi
  exact (hu _ hi.1 _ hi.2).1 j (Nat.le_of_lt_succ hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
