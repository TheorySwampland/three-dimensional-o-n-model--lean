module

public import UniqueCFT.Conformal.Spectrum.Horizontal
public import UniqueCFT.Entropy.Planar.Diagonal.Hull
import UniqueCFT.Entropy.Planar.Matrix
import UniqueCFT.Entropy.Contact.Basis
import Mathlib.Tactic.NormNum

/-! Interior approximable intermediate algebras give internal matrix
approximations for every bounded open region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers

open Set Metric Filter
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable limitHull approximable_of_limitHull)
open UniqueCFT.GNS.Spectrum.Completion (Generated)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}

private theorem nontrivial_of_approximable {S : VonNeumannAlgebra H} (h : Approximable S) :
    Nontrivial H := by
  by_contra hH
  let : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
  obtain ⟨A,⟨n,hn,⟨e⟩⟩,_⟩ := h.finiteApprox.factor
  let : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
  exact zero_ne_one (e.injective (Subsingleton.elim (e 0) (e 1)))

theorem approximable [TopologicalSpace.SeparableSpace H] (hgen : Generated M)
    (h : ∀ D E : Set ℂ, IsOpen D → D.Nonempty → IsOpen E → Bornology.IsBounded E →
      closure D ⊆ E → ∃ S : VonNeumannAlgebra H, M D ≤ S ∧ S ≤ M E ∧ Approximable S)
    (E : Set ℂ) (ho : IsOpen E) (hb : Bornology.IsBounded E) : Approximable (M E) := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · obtain ⟨S,_,_,hS⟩ := h (ball 0 1) (ball 0 2) isOpen_ball
      (nonempty_ball.mpr one_pos) isOpen_ball isBounded_ball
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
    let : Nontrivial H := nontrivial_of_approximable hS
    let U : Set ℂ → Planar.Operators H := fun _ => ∅
    have hEmpty : M ∅ = Planar.algebra U ∅ := by
      apply le_antisymm
      · apply hgen.generate _ _ isOpen_empty
        simp
      · exact Planar.algebra_le.mpr (by simp [U])
    rw [hEmpty]
    exact Planar.approximable_of_scalar (by simp [U])
  obtain ⟨r,hr,hrE⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  obtain ⟨p,hP⟩ := Sweep.exists_probe_exhaustion ho
  let D n := ball z r ∪ Sweep.probeBase (p n)
  have hDo (n : ℕ) : IsOpen (D n) := isOpen_ball.union (hP.open_set n)
  have hDE (n : ℕ) : closure (D n) ⊆ E := by
    change closure (ball z r ∪ Sweep.probeBase (p n)) ⊆ E
    rw [closure_union]
    exact union_subset (closure_ball_subset_closedBall.trans hrE) (hP.inside n)
  have hS (n : ℕ) : ∃ S : VonNeumannAlgebra H, M (D n) ≤ S ∧ S ≤ M E ∧ Approximable S :=
    h (D n) E (hDo n) ⟨z,Or.inl (mem_ball_self hr)⟩ ho hb (hDE n)
  choose S hDS hSE hApprox using hS
  refine approximable_of_limitHull hApprox hSE ?_
  apply hgen.generate E _ ho
  intro w hw
  obtain ⟨d,hd,hcover⟩ := hP.cover w hw
  refine ⟨ball w d,isOpen_ball,mem_ball_self hd,limitHull.eventual ?_⟩
  exact hcover.mono fun n hn => (hgen.mono (hn.trans subset_union_right)).trans (hDS n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers
end
