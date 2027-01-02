module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Outer

/-! Take finite linear combinations after the derivative. The change of coordinates is needed only through one order higher than the requested column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Module Network Selection.Path Selection.Path.Series
open WordJet PowerSeries
open scoped Classical

variable {X I : Type} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Module.Basis I ℝ X)
    {R T : FormalMultilinearSeries ℝ X X} {n : ℕ}

theorem through (h : Align.Through (n+1) R T) (f : I → X → Direction) (x y : X) :
    coeff n (pull b R f x y) = coeff n (pull b T f x y) := by
  rw [pull,pull,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj => ?_
  have he := (Align.Through.refl (n+1) (Arm.represent (f i))).comp h
  rw [component_coeff,component_coeff,h.derivative _ (Nat.sub_le ..),Profile.ray,coeff_mk,
    Profile.ray,coeff_mk,he _ (mem_range.mp hj).le]

theorem pull_sum {α : Type} [Fintype α] (ht : T 0 = 0)
    (f : α → I → X → Direction) (hf : ∀ a i, Arm.Graded (f a i)) (x y : X) :
    pull b T (fun i z => ∑ a, f a i z) x y = ∑ a, pull b T (f a) x y := by
  change (∑ i, replace T (fun z => ∑ a, f a i z) x * Profile.ray (component b T i y) x) = _
  have he (i : I) := replace_sum (s := univ) (f := fun a => f a i) ht (fun a _ => hf a i) x
  simp_rw [he,sum_mul]
  rw [sum_comm]
  rfl

theorem pull_mul (ht : T 0 = 0) (c : ℝ)
    (f : I → X → Direction) (hf : ∀ i, Arm.Graded (f i)) (x y : X) :
    pull b T (fun i z => C c * f i z) x y = C c * pull b T f x y := by
  change (∑ i, replace T (fun z => C c * f i z) x * Profile.ray (component b T i y) x) = _
  rw [pull,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [replace_mul ht (Arm.Graded.constant _) (hf i),replace_constant ht,mul_assoc]
  rfl

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction)

theorem pull_outer (ht : T 0 = 0) (s i j : ℕ)
    (h : ∀ k a, Arm.Graded (fun x => E s j (marks F i j k) x (b a)))
    (x y : X) (a : ι) :
    pull b T (fun u z => outer B E i j s z (b u) a) x y =
      C (volume F i j) * ∑ c, C (B.fold (a,c)) * ∑ k, C (F.ends.left c k) *
        pull b T (fun u z => E s j (marks F i j k) z (b u)) x y := by
  let f c k u z := C (F.ends.left c k) * E s j (marks F i j k) z (b u)
  let g c u z := ∑ k, f c k u z
  let t c u z := C (B.fold (a,c)) * g c u z
  have hf c k u : Arm.Graded (f c k u) := (Arm.Graded.constant _).mul (h k u)
  have hg c u : Arm.Graded (g c u) := Arm.Graded.sum fun k _ => hf c k u
  have ht' c u : Arm.Graded (t c u) := (Arm.Graded.constant _).mul (hg c u)
  change pull b T (fun u z => C (volume F i j) * ∑ c, t c u z) x y = _
  rw [pull_mul b ht _ (fun u z => ∑ c, t c u z) (fun u => Arm.Graded.sum fun c _ => ht' c u),
    pull_sum b ht t ht']
  refine congrArg (_ * ·) (sum_congr rfl fun c _ => ?_)
  unfold t
  rw [pull_mul b ht _ (g c) (hg c)]
  unfold g
  rw [pull_sum b ht _ (hf c)]
  refine congrArg (_ * ·) (sum_congr rfl fun k _ => ?_)
  exact pull_mul b ht _ _ (h k) x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
