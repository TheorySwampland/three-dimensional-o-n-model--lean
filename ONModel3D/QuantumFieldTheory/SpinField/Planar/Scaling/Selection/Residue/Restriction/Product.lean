module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Pull

/-! On the iterated filter the power-series product is accurate to
the first omitted degree, even for moving operators. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Asymptotics Filter Finset Meet Selection.Path FormalMultilinearSeries
open scoped Topology

variable {σ E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter σ} {m : ℕ}

theorem arg_eq (v : σ → FormalMultilinearSeries ℝ ℝ E) (m : ℕ) :
    arg v m = poly m (fun s => (v s).coeff) := by
  funext x
  simp only [arg, jet_eq_sum, term, Function.comp_apply, apply_eq_pow_smul_coeff, poly, power]

theorem product {A : σ → FormalMultilinearSeries ℝ ℝ (F →L[ℝ] G)}
    {f : σ → FormalMultilinearSeries ℝ ℝ F} (hA : BoundedCoeff l A) (hf : BoundedCoeff l f)
    (m : ℕ) :
    (fun x => arg A m x (arg f m x) -
      poly m (fun s => coeffApply (A s).coeff (f s).coeff) x) =o[testing l] power m := by
  have ht := (bounded_change hA visits).product (bounded_change hf visits) parameter m
  simp only [← norm_pow, isBigO_norm_right] at ht
  refine (ht.trans_isLittleO (next m)).congr_left fun x => ?_
  refine congrArg (arg A m x (arg f m x) - ·) (sum_congr rfl fun i _ => ?_)
  simp only [productTerm, Function.comp_apply, coeffApply, apply_eq_pow_smul_coeff, smul_sum,
    _root_.smul_apply, map_smul, power, smul_smul]
  refine sum_congr rfl fun j hj => ?_
  rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))]

section
variable {ι : Type*} {k : Filter ι} {A B : ι → F →L[ℝ] G} {x y : ι → F} {z : ι → ℝ}

theorem action (hA : A =O[k] fun _ => (1:ℝ)) (hy : y =O[k] fun _ => (1:ℝ))
    (hop : (fun i => A i - B i) =o[k] z) (hv : (fun i => x i - y i) =o[k] z) :
    (fun i => A i (x i) - B i (y i)) =o[k] z := by
  have hu : (fun i => A i (x i - y i)) =o[k] z := by
    refine (IsBigO.of_norm_le fun i => (A i).le_opNorm (x i - y i)).trans_isLittleO ?_
    simpa only [one_mul] using hA.norm_left.mul_isLittleO hv.norm_left
  have hw : (fun i => (A i - B i) (y i)) =o[k] z := by
    refine (IsBigO.of_norm_le fun i => (A i - B i).le_opNorm (y i)).trans_isLittleO ?_
    simpa only [mul_one] using hop.norm_left.mul_isBigO hy.norm_left
  exact (hu.add hw).congr_left fun i => by rw [map_sub, _root_.sub_apply, sub_add_sub_cancel]

end

variable {A : σ → FormalMultilinearSeries ℝ E (F →L[ℝ] G)}
    {f : σ → FormalMultilinearSeries ℝ E F} {v : σ → FormalMultilinearSeries ℝ ℝ E}

theorem composed_product (hv : BoundedCoeff l v) (h₀ : ∀ s, v s 0 = 0)
    (hA : BoundedCoeff l A) (hf : BoundedCoeff l f) (m : ℕ) :
    (fun x => jet (A ∘ Prod.snd) m (arg v m) x (jet (f ∘ Prod.snd) m (arg v m) x) -
      poly m (fun s => coeffApply (pull A v s) (pull f v s)) x) =o[testing l] power m := by
  have ht := product (bounded_comp hv hA) (bounded_comp hv hf) m
  have hu := (bounded_change (bounded_comp hv hf) visits).jet_le parameter m
  change arg (fun s => (f s).comp (v s)) m =O[testing l] fun _ => (1:ℝ) at hu
  simp only [arg_eq] at ht hu
  have he := action ((bounded_change hA visits).jet_le
    ((arg_order hv h₀ m).trans_tendsto parameter) m) hu
    (composed hv h₀ hA m) (composed hv h₀ hf m)
  exact (he.add ht).congr_left fun _ => sub_add_sub_cancel _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
