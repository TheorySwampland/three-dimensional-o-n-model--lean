module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Definition

/-! The three positive labels are the origin, the tip, and the moving
mark. Column zero is the remote point and column one is the local
negative insertion. Only the first two rows need the charge cap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open List (replicate)

theorem mark_identity {F : Stable.Data (Fin 3)} {d : ℕ} {q B p : ℝ}
    (h : Stable.Result F) (hd : 2 ≤ d) (hq : 0 < q)
    (hc : ∀ P : List (Fin 3), P.length = d → F P (replicate d 0) = (q : ℂ))
    (hz : ∀ i : Fin 3, i = 0 ∨ i = 1 → F (replicate (d+1) i) (1 :: replicate d 0) = 0)
    (hx : (F [0] [1]).re ≤ B) (hy : (F [1] [1]).re ≤ B)
    (hl : 1 ≤ q * (F [1] [1]).re - (d : ℝ) * q * (F [0] [1]).re)
    (hp : (F [2] [1]).re = p) :
    let A := Top.marked F (1 :: replicate d 0) 0 1 2 d
    let K := Top.K F (1 :: replicate d 0) 0 1 d
    1 ≤ K ∧ (∀ i, i ≤ 2 → |A i - q*p| ≤ (d : ℝ)*q*B) ∧
      2*A 1 - A 0 - A 2 = 2/(d : ℝ)*K := by
  have he (u : Fin d → Fin 3) :
      F (List.ofFn (![0,1,2] ∘ u)) (replicate d 0) = (q : ℂ) :=
    hc _ List.length_ofFn
  have hk := Top.K_bound_three h.symmetric he (h.edge 1 1 _ _)
  have ht := Top.divides h.symmetric h.halfPlane (l := 1) hq he
  refine ⟨?_,?_,ht.defect h.symmetric hd (hz 0 (.inl rfl)) (hz 1 (.inr rfl))⟩
  · linarith only [hl,(abs_le.mp hk).1]
  · intro i hi
    rw [← hp]
    exact Top.marked_bound h hq.le he hx hy (hi.trans hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
