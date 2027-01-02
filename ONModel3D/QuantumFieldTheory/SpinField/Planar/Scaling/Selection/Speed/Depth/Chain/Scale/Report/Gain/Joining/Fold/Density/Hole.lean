module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Physical

/-! A hole reads the translated charge and the original test on their joint support. The vacuum subtraction uses the very same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Reference Finset PowerSeries WordJet
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor.Insert (pair)
open Meet.Reading (project)
open scoped Classical

variable {A X : Type} {S : Finset Site}

def region (j : ℕ) (c : Site) (S : Finset Site) :=
  StatisticalMechanics.move c (box (j^2)) ∪ S

def probe {j : ℕ} (c : Site) (f : (↥S → A) → ℝ) : (↥(region j c S) → A) → ℝ :=
  f ∘ project subset_union_right

def translated {j : ℕ} (c : Site) (v : (↥(box (j^2)) → A) → Direction) :
    (↥(region j c S) → A) → Direction :=
  v ∘ crop subset_union_left

variable [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)

def hole (v : X → X → (↥(box (j^2)) → A) → Direction)
    (x y : X) (c : Site) (f : (↥S → A) → ℝ) : Direction :=
  pair (Lag.read U s j x) (probe (j := j) c f) (translated c (v x y))

theorem hole_graded (v : X → X → (↥(box (j^2)) → A) → Direction)
    (y : X) (hv : ∀ a, Arm.Graded (fun z => v z y a))
    (c : Site) (f : (↥S → A) → ℝ) :
    Arm.Graded (fun x => hole U s j v x y c f) := by
  unfold hole pair
  refine Arm.Graded.sub (Arm.Graded.mul ?_ ?_) (Arm.Graded.mul ?_ ?_)
  · exact Lag.read_graded U s j fun _ => (hv _).mul (Arm.Graded.constant _)
  · exact Lag.read_graded U s j fun _ => Arm.Graded.one
  · exact Lag.read_graded U s j fun _ => hv _
  · exact Lag.read_graded U s j fun _ => Arm.Graded.constant _

theorem read_project (h : TreeJet.Consistent U s (-(j:ℤ))) {T : Finset Site} (hi : S ⊆ T)
    (x : X) (f : (↥S → A) → Direction) :
    Lag.read U s j x f = Lag.read U s j x (f ∘ project hi) := by
  have he (d : ℕ) := congrFun (h hi (fun a => coeff d (f a))) x
  ext n
  simp only [Lag.read,map_sum,coeff_mul,Function.comp_apply]
  rw [sum_comm,sum_comm (s := (univ : Finset (↥T → A)))]
  refine sum_congr rfl fun i _ => ?_
  have ht := congrArg (coeff i.1) (he i.2)
  simp only [Profile.test,map_sum,coeff_C_mul,Function.comp_apply] at ht
  simpa only [mul_comm] using ht

theorem larger (h : TreeJet.Consistent U s (-(j:ℤ))) {T : Finset Site}
    (v : X → X → (↥(box (j^2)) → A) → Direction)
    (x y : X) (c : Site) (f : (↥S → A) → ℝ) (hi : region j c S ⊆ T) :
    hole U s j v x y c f =
      pair (Lag.read U s j x) (probe (j := j) c f ∘ project hi)
        (translated c (v x y) ∘ project hi) := by
  unfold hole pair
  rw [read_project U s j h hi,read_project U s j h hi,read_project U s j h hi,
    read_project U s j h hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
