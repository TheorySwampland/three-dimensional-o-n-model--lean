module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Filter

/-!
# Both diagonal momentum variables after fourth differences

For either direction the transverse decay suffices to insert the
longitudinal difference into each of the two one-sided moment tails.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

variable {c : Table}

structure Direction (c : Table) : Prop where
  decay : ∃ B, ∀ j, Decay (fun i => c i j) B
  positive : Tail (fun i j => difference (c i) j)
  negative : Tail (fun i j => difference (c (-i)) j)

theorem Direction.summable (h : Direction c) (h' : Direction (Function.swap c)) :
    Summable (Function.uncurry (repair c)) := by
  obtain ⟨_,he⟩ := h.decay
  obtain ⟨_,hf⟩ := h'.decay
  exact two_summable he hf

theorem Direction.filtered (h : Direction c) (h' : Direction (Function.swap c)) :
    Tail (repair c) ∧ Tail (fun i j => repair c (-i) j) := by
  obtain ⟨_,hf⟩ := h'.decay
  have hs (i) : Summable (difference (c i)) := (hf i).summable
  refine ⟨shifted (c := fun i j => difference (c i) j) hs h.positive, ?_⟩
  have he : (fun i j => repair c (-i) j) =
      (fun i j => difference (fun k => difference (c (-k)) j) i) := by
    funext i j
    have hu := difference_neg (fun k => difference (c k) j) (-i)
    rw [neg_neg] at hu
    exact hu.symm
  rw [he]
  exact shifted (c := fun i j => difference (c (-i)) j) (fun i => hs (-i)) h.negative

theorem repaired_fourier_swap (c : Table) :
    fourier (repair (Function.swap c)) = Function.swap (fourier (repair c)) := by
  funext q p
  let f := fun x : ℤ × ℤ => (repair c x.1 x.2 : ℂ) * wave x.1 p * wave x.2 q
  change (∑' x : ℤ × ℤ, (repair (Function.swap c) x.1 x.2 : ℂ) *
      wave x.1 q * wave x.2 p) = ∑' x, f x
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq f]
  refine tsum_congr fun x => ?_
  have he : repair (Function.swap c) x.1 x.2 = repair c x.2 x.1 :=
    (repair_swap c x.2 x.1).symm
  rw [he]
  exact mul_right_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
