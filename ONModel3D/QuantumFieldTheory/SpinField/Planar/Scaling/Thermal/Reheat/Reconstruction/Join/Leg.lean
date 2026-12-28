module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
import Mathlib.Tactic.Abel

/-! At fixed temperature an additional dipole contributes the product
of the old reading and its two-point function. The error is bounded by
a sum over old negative labels, where the new negative end substitutes
for one such label. This statement permits lattice coincidences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join

open Critical NonGaussian StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm
open Heat.Sign (single)

variable {n : ℕ} {β : ℝ} {s : Fin n → Bool} {x : Fin n → Site}

def negative (s : Fin n → Bool) := Finset.univ.filter fun i => ¬ s i = true

private def plus (s : Fin n → Bool) (x : Fin n → Site) :=
  (Finset.univ.filter fun i => s i = true).toList.map x

private def minus (s : Fin n → Bool) (x : Fin n → Site) :=
  (negative s).toList.map x

private theorem sign_labels (s : Fin n → Bool) (x : Fin n → Site) :
    Heat.Sign.charge s x = labels (plus s x) / labels (minus s x) := by
  simp only [Heat.Sign.charge,single,Finset.prod_ite,plus,minus,negative,labels,List.map_map,
    Finset.prod_map_toList,Function.comp_def,div_eq_mul_inv,Finset.prod_inv_distrib]

theorem local_sign (s : Fin n → Bool) (x : Fin n → Site) : LocalCharge (Heat.Sign.charge s x) := by
  rw [sign_labels]
  exact (local_labels _).div (local_labels _)

private theorem substitution {i : Fin n} (hi : i ∈ negative s) (x : Fin n → Site) (y : Site) :
    Heat.Sign.charge s (Function.update x i y) =
      Heat.Sign.charge s x * evaluation (x i) / evaluation y := by
  have hu : (∏ j ∈ Finset.univ.erase i, single (s j) (Function.update x i y j)) =
      ∏ j ∈ Finset.univ.erase i, single (s j) (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have h := (Finset.mem_filter.mp hi).2
  unfold Heat.Sign.charge
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => single (s j) (x j)) (Finset.mem_univ i),
    hu, Function.update_self]
  simp only [single,ite_eq_right h]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv]
  abel

def residue (β : ℝ) (s : Fin n → Bool) (x : Fin n → Site) (u v : Site) : ℝ :=
  ∑ i ∈ negative s, readCharge (freeState β) (Heat.Sign.charge s (Function.update x i v)) *
    spinTwoPoint (freeState β) (x i - u)

def enlarged (s : Fin n → Bool) (x : Fin n → Site) (u v : Site) : Charge Site :=
  Heat.Sign.charge s x * (evaluation u / evaluation v)

theorem upper (hb : 0 ≤ β) (s : Fin n → Bool) (x : Fin n → Site) (u v : Site) :
    readCharge (freeState β) (enlarged s x u v) ≤
      readCharge (freeState β) (Heat.Sign.charge s x) * spinTwoPoint (freeState β) (v-u) +
      residue β s x u v := by
  have hl : LocalCharge (enlarged s x u v) :=
    (local_sign s x).mul ((local_evaluation u).div (local_evaluation v))
  have he : enlarged s x u v / 1 = evaluation u * labels (plus s x) / labels (v :: minus s x) := by
    rw [div_one,enlarged,sign_labels,labels_cons]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  have h := freeState_leg hb hl local_one u _ _ he
  have hv : enlarged s x u v * evaluation v / evaluation u = Heat.Sign.charge s x := by
    rw [enlarged,mul_assoc,div_mul_cancel,mul_div_cancel_right]
  simp only [readCharge_one,mul_one,legSum_cons,hv,one_mul,freeState_dipole hb] at h
  refine h.trans_eq ?_
  apply congrArg (readCharge (freeState β) (Heat.Sign.charge s x) *
    spinTwoPoint (freeState β) (v-u) + ·)
  simp only [legSum,minus,List.map_map,Finset.sum_map_toList,residue]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.comp_apply,substitution hi]
  apply congrArg (· * spinTwoPoint (freeState β) (x i - u))
  apply congrArg (readCharge (freeState β))
  unfold enlarged
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

theorem lower (hb : 0 ≤ β) (s : Fin n → Bool) (x : Fin n → Site) (u v : Site) :
    readCharge (freeState β) (Heat.Sign.charge s x) * spinTwoPoint (freeState β) (v-u) -
      residue β s x v u ≤ readCharge (freeState β) (enlarged s x u v) := by
  have h := freeState_ginibre hb (local_sign s x)
    ((local_evaluation u).div (local_evaluation v))
  rw [freeState_dipole hb, div_eq_mul_inv _ (evaluation u / evaluation v), inv_div] at h
  have he : spinTwoPoint (freeState β) (u-v) = spinTwoPoint (freeState β) (v-u) := by
    rw [← neg_sub v u,spinTwoPoint_neg (freeState_stationary hb)]
  have hu := upper hb s x v u
  rw [he] at hu
  unfold enlarged at hu ⊢
  linarith only [h,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join
end
