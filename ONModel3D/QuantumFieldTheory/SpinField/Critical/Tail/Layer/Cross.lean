module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Grid

/-! Apply the compact feature construction to two real spin replicas
on a transverse square. Each interlayer bond appears once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

abbrev Coord (N : ℕ+) (Q : ℕ) := Cell Q × Bool × Fin N

variable {N : ℕ+} {Q n l : ℕ} {β ε t : ℝ}

def coord (i : Coord N Q) : C(Patch N Q,ℝ) :=
  ⟨fun x => if i.2.1 then (x i.1).1.val i.2.2 else (x i.1).2.val i.2.2, by
    split
    · exact (EuclideanSpace.proj i.2.2).continuous.comp
        (continuous_subtypeVal.comp (continuous_apply i.1).fst)
    · exact (EuclideanSpace.proj i.2.2).continuous.comp
        (continuous_subtypeVal.comp (continuous_apply i.1).snd)⟩

theorem coord_separates (x y : Patch N Q) (h : x ≠ y) : ∃ i, coord i x ≠ coord i y := by
  by_contra! he
  apply h
  funext i
  exact Prod.ext
    (Subtype.ext (PiLp.ext fun j => he (i,true,j)))
    (Subtype.ext (PiLp.ext fun j => he (i,false,j)))

theorem cross_exponential (β : ℝ) (x y : Patch N Q) :
    DotKernel.exponential β coord x y = cross β x y := by
  rw [DotKernel.exponential_apply,cross,Fintype.sum_prod_type]
  refine congrArg (fun z => Real.exp (β*z)) (Finset.sum_congr rfl ?_)
  intro i _
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [coord,ContinuousMap.coe_mk,ite_true,Bool.false_eq_true,ite_false]
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,
    real_inner_comm (y i).2.val (x i).2.val,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial]

theorem cross_swap (β : ℝ) (x y : Patch N Q) : cross β y x = cross β x y := by
  rw [← cross_exponential,← cross_exponential,DotKernel.exponential_apply,
    DotKernel.exponential_apply]
  exact congrArg (fun z => Real.exp (β*z)) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

def difference (β : ℝ) (f g : C(Patch N Q,ℝ)) (x y : Patch N Q) : ℝ :=
  (f x * g y - g x * f y) / cross β x y

def insertion (β : ℝ) (f g : C(Patch N Q,ℝ)) (t : ℝ) (x y : Patch N Q) : ℝ :=
  1 + t * difference β f g x y

theorem continuous_difference (β : ℝ) (f g : C(Patch N Q,ℝ)) :
    Continuous (Function.uncurry (difference β f g)) :=
  (((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).sub
    ((g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd))).div
      (continuous_cross N Q β) (fun _ => (cross_pos _ _ _).ne')

theorem continuous_insertion (β : ℝ) (f g : C(Patch N Q,ℝ)) (t : ℝ) :
    Continuous (Function.uncurry (insertion β f g t)) :=
  continuous_const.add (continuous_const.mul (continuous_difference β f g))

theorem cross_insertion (β : ℝ) (f g : C(Patch N Q,ℝ)) (t : ℝ) (x y : Patch N Q) :
    cross β x y * insertion β f g t x y =
      perturb (DotKernel.exponential β coord) f g t x y := by
  rw [perturb_apply,cross_exponential,insertion,difference,mul_add,mul_one,
    mul_left_comm (cross β x y),mul_div_cancel₀ _ (cross_pos β x y).ne']

theorem insertion_pos {f g : C(Patch N Q,ℝ)}
    (ht : Positive (perturb (DotKernel.exponential β coord) f g t)) (x y : Patch N Q) :
    0 < insertion β f g t x y := by
  have h := ht x y
  rw [← cross_insertion] at h
  exact pos_of_mul_pos_right h (cross_pos β x y).le

theorem block_bound (hβ : 0 < β) (p : Fin n → Coord N Q) (q : Fin l → Coord N Q)
    (ht : Positive (perturb (DotKernel.exponential β coord) (term β coord p) (term β coord q) t))
    (hε : 0 < ε) :
    ∃ D : ℝ, ∀ k d : ℕ, BlockBound k d β (insertion β (term β coord p) (term β coord q) t)
      (Real.exp (((d*d:ℕ):ℝ) * D + (2^(k+2):ℝ) * ((d*d:ℕ):ℝ) * (2*t^2+ε))) := by
  obtain ⟨D,hD⟩ := transfer hβ coord p q t ht hε
  refine ⟨D,?_⟩
  intro k d X _ _ _ _ _ μ _ U R hU hu hR
  have hb := hD k (d*d) μ hU hu hR
  have he : evaluate (DotKernel.exponential β (coord (N := N) (Q := Q))) = cross β :=
    funext fun x => funext fun y => cross_exponential β x y
  have he' : evaluate (perturb (DotKernel.exponential β coord)
      (term β coord p) (term β coord q) t) =
      fun x y => cross β x y * insertion β (term β coord p) (term β coord q) t x y :=
    funext fun x => funext fun y => (cross_insertion _ _ _ _ x y).symm
  rw [he',he] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
