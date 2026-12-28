module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Sheet

/-! All conjugates above a monomial change of base parameters give a
single cover whose kernel is the prescribed branch. Its trace condition
follows from the number of sheets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization

open MvPowerSeries Module Selection.Projection
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β γ κ B : Type} [Fintype ι] [Fintype β] [Fintype γ] [Fintype κ]
    [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra (Formal β) B] [IsTorsionFree (Formal β) B] [Module.Finite (Formal β) B]

attribute [local instance] FractionRing.liftAlgebra

theorem full_cover (π : Formal ι →ₐ[ℂ] B) (u : Formal β →ₐ[ℂ] Formal ι)
    (hu : ∀ i, Conv (u (X i))) (hπ : ∀ s, π (u s) = algebraMap (Formal β) B s)
    (m : β → γ →₀ ℕ) (h0 : ∀ j, m j ≠ 0) (hi : Function.Injective (exponent m))
    (A : κ → B →ₐ[ℂ] Formal γ) (hd : Function.Injective A)
    (hn : Fintype.card κ = finrank (Formal β) B)
    (hc : ∀ k x, A k (algebraMap (Formal β) B x) = monomialTarget m h0 x)
    (hx : ∀ k i, Conv (A k (π (X i)))) :
    ∃ (J : Type) (_ : Fintype J) (D : Cover ι β γ κ J),
      D.ideal = RingHom.ker π ∧ Regular D := by
  have : IsDomain (Formal β) := NoZeroDivisors.to_isDomain _
  have hn' : 0 < Fintype.card κ := by
    rw [hn,← IsFractionRing.finrank_eq (Formal β) (FractionRing (Formal β)) B (FractionRing B)]
    exact finrank_pos
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp hn'
  let v := monomialTarget m h0
  have hv : Function.Injective v.toRingHom := target_injective h0 hi
  let a (k : κ) := (A k).comp π
  let f (k : κ) := (A k).toRingHom
  have hf : Function.Injective f := by
    intro i j hij
    apply hd
    exact AlgHom.ext fun x => DFunLike.congr_fun hij x
  have ht (x : Formal ι) : ∃ p, v p = ∑ i, a i x := trace v.toRingHom hv f hf hc hn (π x)
  have he (k : κ) (s : Formal β) : a k (u s) = v s := by
    change A k (π (u s)) = _
    rw [hπ,hc]
  obtain ⟨J,_,D,ha,hD⟩ := assemble a u v (fun _ => local_formal _) hx
    (local_formal _) hu (local_formal _) hv (reflects h0 hi) he ht
  refine ⟨J,inferInstance,D,?_,hD⟩
  rw [Cover.ideal,ha]
  ext x
  have hj : Function.Injective (f k) := sheet_injective v.toRingHom hv (f k) (hc k)
  rw [Ideal.mem_iInf,RingHom.mem_ker]
  constructor
  · intro h
    exact (map_eq_zero_iff (f k) hj).mp (h k)
  intro h i
  change A i (π x) = 0
  rw [h,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization
end
