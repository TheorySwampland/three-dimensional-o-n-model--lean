module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Hull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote

/-! All differentiated entries in the Gram matrix are ordinary
two-template readings on the unit sphere, including the empty family. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Network Network.Flow
open Flow.Mark (Book gram moment)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Matrix Classical

variable {κ R : Type} [Fintype κ] [CommRing R] [Algebra ℝ R]
    {F : Network.Flow.Frame κ} {b : Book κ} {n : ℕ}
    {L : Flow.Mark.Space R →ₗ[R] R} {D : Module.End R (κ → R)}
    {X : Family → R}
    (hf : Fit F) (hc : Slot.Placement F (1/3)) (hp : b.Printed L D F X)

local notation "Pairs" => Fin F.ends.count × Fin F.ends.count

include hf hc hp in
theorem facing_entry (i j : κ) :
    Book.entry (gram F L) i j =
      ∑ q : Pairs, algebraMap ℝ R (F.ends.left i q.1 * F.ends.right j q.2) *
        X (F.bridge q.1 q.2 0) := by
  rw [Book.entry,Flow.Mark.gram_entry]
  refine (Flow.Mark.matrix_entry F L 1 i j).trans ?_
  refine Finset.sum_congr rfl fun q _ => congrArg (_ * ·) ?_
  have ht : Flow.Room.Proper F (F.bridge q.1 q.2 0) :=
    Flow.Room.facing_proper hf hc q.1 q.2
  have ho : Plain (F.bridge q.1 q.2 0) :=
    (F.topWord_plain q.1 Network.Flow.Frame.unit.2).join (F.lowWord_plain q.2)
  rw [b.state_eq L D hp ht.legal ht.tuned,b.plain L D hf ht.legal ho]
  exact Flow.Mark.view_word L _ _

private theorem dot_scalar (x : Jet ℂ (n+1)) (a : ℝ) :
    Jet.dot n (algebraMap ℝ _ a * x) = algebraMap ℝ _ a * Jet.dot n x := by
  rw [← Algebra.smul_def,← Algebra.smul_def]
  exact map_smul ((Jet.dot n).restrictScalars ℝ) a x

variable (σ : R →ₐ[ℝ] Jet ℂ (n+1))

include hf hc hp in
theorem facing_dot :
    (σ.toRingHom.mapMatrix (Matrix.of (Book.entry (gram F L)))).map (Jet.dot n) =
      endpoint F (fun q => Jet.dot n (σ (X (F.bridge q.1 q.2 0)))) := by
  ext i j
  change Jet.dot n (σ (Book.entry (gram F L) i j)) = _
  rw [facing_entry hf hc hp,endpoint_apply]
  simp only [map_sum,map_mul σ,AlgHom.commutes,dot_scalar]

include hf hc hp in
theorem clamp_dot (hd : ∀ y, gram F L (D y) = y)
    (U : Module.End (Jet ℂ n) (κ → Jet ℂ n))
    (hU : ∀ i j, Book.entry U i j = Jet.project n (σ (Book.entry D i j))) (q : Pairs) :
    Chain.clamp F (fun i j => -Jet.dot n (σ (Book.entry D i j))) q =
      ∑ p : Pairs, Chain.clamp F (Book.entry U) (p.1,q.2) *
        Chain.clamp F (Book.entry U) (q.1,p.2) * Jet.dot n (σ (X (F.bridge p.1 p.2 0))) := by
  let T := σ.toRingHom.mapMatrix (Matrix.of (Book.entry D))
  have hT : T.map (Jet.project n) = Matrix.of (Book.entry U) := by
    ext i j
    exact (hU i j).symm
  have he := congrArg σ.toRingHom.mapMatrix (Book.entry_mul _ _ hd)
  rw [map_mul,map_one] at he
  have hi := inverse_dot he
  rw [hT,facing_dot hf hc hp σ] at hi
  change Chain.clamp F (-(T.map (Jet.dot n))) q = _
  rw [hi]
  exact contracted F (Matrix.of (Book.entry U)) _ q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
