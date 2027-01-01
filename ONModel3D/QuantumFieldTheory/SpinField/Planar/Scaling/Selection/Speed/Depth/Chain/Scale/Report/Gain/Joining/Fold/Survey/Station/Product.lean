module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Switch

/-! Replace an inner symbol by a fresh draw given the base. This keeps the outer joint marginal and permits zero-probability private symbols. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference WordJet
open Radial.Magnetic.Word.Random (Kernel)
open Radial.Magnetic.Word.Ring (swap exchange)
open UniqueCFT.Report (Law)
open scoped Classical

variable {B I J : Type} [Fintype B] [Fintype I] [Fintype J] {ε : ℝ}
    {q : B × I × J → ℝ}

theorem apply_const {X Y : Type} [Fintype Y] (M : Kernel X Y) (x : X) (v : ℝ) :
    apply M x (fun _ => v) = v := by
  rw [apply,← sum_mul,M.one,one_mul]

def average (U : Kernel B I) (f : B × I × J → ℝ) (t : B × I × J) :=
  apply U t.1 fun i => f (t.1,i,t.2.2)

def product (q : B × I × J → ℝ) (U : Kernel B I) (t : B × I × J) :=
  U.mass t.1 t.2.1 * ∑ i, q (t.1,i,t.2.2)

theorem product_test (q : B × I × J → ℝ) (U : Kernel B I) (f : B × I × J → ℝ) :
    (∑ t, product q U t * f t) = ∑ t, q t * average U f t := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm,sum_comm (f := fun i j => q (b,i,j) * average U f (b,i,j))]
  refine sum_congr rfl fun j _ => ?_
  simp only [product,average,apply]
  rw [← sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_comm (U.mass _ _),mul_assoc]

theorem product_base (q : B × I × J → ℝ) (U : Kernel B I) (t : B × I × J) :
    WordJet.Shield.mass univ q Prod.fst t = WordJet.Shield.mass univ (product q U) Prod.fst t := by
  let g (v : B × I × J) := if v.1 = t.1 then (1:ℝ) else 0
  have he : average U g = g := by
    funext v
    exact apply_const U v.1 (g v)
  have hm := product_test q U g
  rw [he] at hm
  simpa only [WordJet.Shield.mass,sum_filter,g,mul_ite,mul_one,mul_zero] using hm.symm

theorem product_preserved (q : B × I × J → ℝ) (U : Kernel B I) :
    WordJet.Shield.Preserved univ Prod.fst Radial.Magnetic.Word.Ring.swap (product q U) := by
  rintro ⟨b,i,j⟩ _ ⟨d,k,l⟩ _ h
  change b = d at h
  subst d
  simp only [product,Radial.Magnetic.Word.Ring.swap]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
