module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mean.Limit

/-! A complex spin word on two independent copies of the free state.
Its real part is the physical reading before tilting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open scoped ComplexConjugate

def product (z : Reflect.Pair) (P N : Legs) : ℂ :=
  (P.map (spin (angles z))).prod * conj (N.map (spin (angles z))).prod

/-- Exchange the two copies at every occurrence of a label. -/
def swap (P : Legs) : Legs := P.map fun i => (!i.1,i.2)

variable (z : Reflect.Pair)

theorem product_re (P N : Legs) :
    (product z P N).re = word (spin (angles z)) P N := rfl

@[simp] theorem product_nil : product z [] [] = 1 := by simp [product]

theorem product_append (P N P' N' : Legs) :
    product z (P ++ P') (N ++ N') = product z P N * product z P' N' := by
  simp only [product,List.map_append,List.prod_append,map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem product_comm (P N : Legs) : product z N P = conj (product z P N) := by
  rw [product,product,map_mul,starRingEnd_self_apply,mul_comm]

theorem product_perm {P P' N N' : Legs} (hp : P.Perm P') (hn : N.Perm N') :
    product z P N = product z P' N' := by
  rw [product,product,(hp.map _).prod_eq,(hn.map _).prod_eq]

theorem continuous_product (P N : Legs) : Continuous (fun s => product s P N) := by
  have hp (l : Legs) : Continuous (fun s => (l.map (spin (angles s))).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons i l ih => exact ((continuous_spin i).comp continuous_angles).mul ih
  exact (hp P).mul (Complex.continuous_conj.comp (hp N))

theorem product_swap (P N : Legs) :
    product z (swap P) (swap N) = product z.swap P N := by
  have he : spin (angles z) ∘ (fun i : Bool × Site => (!i.1,i.2)) = spin (angles z.swap) := by
    funext i
    rcases i with ⟨(_|_),i⟩ <;> rfl
  simp only [product,swap,List.map_map,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
end
