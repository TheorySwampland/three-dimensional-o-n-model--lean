module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Barrier

/-! Private random coordinates can be averaged out while keeping
only the active reports in the inner box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Reading (project)
open UniqueCFT.Report (Law)
open Ladder (Level Table)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X A : Type} [Fintype X] {m n N L : ℕ} {b : Site → X → A}
    {D : Sensor X 0 L} {ν : ProbabilityMeasure Ω}
variable {B : Type} [Fintype B] {κ : Site → Level X B}

structure Padding (b : Site → X → A) (κ : Site → Level X B) where
  decode : Site → B → X
  recover : ∀ i x y, (κ i).prob x y ≠ 0 → b i (decode i y) = b i x
  depends : ∀ i x y, b i x = b i y → (κ i).prob x = (κ i).prob y

def padMass (κ : Site → Level X B) (x : Word X N) (y : Word B N) : ℝ :=
  ∏ i, (κ i.val).prob (x i) (y i)

theorem padMass_total (κ : Site → Level X B) (x : Word X N) :
    ∑ y, padMass κ x y = 1 :=
  (Fintype.prod_sum fun (i : ↥(box N)) a => (κ i.val).prob (x i) a).symm.trans
    (prod_eq_one fun i _ => (κ i.val).total (x i))

def padGuess (κ : Site → Level X B) (h : box n ⊆ box N) (g : Word B n → ℝ) (x : Word X N) :=
  ∑ y, padMass κ x y * g (project h y)

theorem Padding.sees (a : Padding b κ) (h : box n ⊆ box N) (g : Word B n → ℝ) :
    Sees (localChart b h) (padGuess κ h g) := by
  intro x y he
  refine mean_congr (S := fun i : ↥(box N) => i.val ∈ box n)
    (m := fun i : ↥(box N) => (κ i.val).prob (x i))
    (m' := fun i : ↥(box N) => (κ i.val).prob (y i))
    (F := fun z => g (project h z))
    (fun i => (κ i.val).total _) (fun i => (κ i.val).total _) ?_ ?_
  · exact fun u v e => congrArg g (funext fun i => e _ i.property)
  intro i hi
  exact a.depends i.val _ _ (congrFun he ⟨i.val,hi⟩)

def Padding.patch (a : Padding b κ) (η : Word B n) (z : Table X B N) : Word X N := fun i =>
  if hi : i.val ∈ domain n then
    a.decode i.val (η ⟨i.val,Critical.Cut.box_subset (Nat.sub_le n 4) hi⟩)
  else (z i).1

theorem Padding.reads (a : Padding b κ) (η : Word B n) (H : Word X N → ℝ) :
    ReadsOn (fun i : ↥(box N) => ¬ i.val ∈ (domain n : Set Site))
      (fun z => H (a.patch η z)) := by
  intro x y he
  refine congrArg H (funext fun i => ?_)
  by_cases hi : i.val ∈ domain n
  · simp only [Padding.patch,dite_eq_left hi]
  simp only [Padding.patch,dite_eq_right hi,he i hi]

theorem Padding.edge (a : Padding b κ) {H : Word X N → ℝ} (hH : Edge b n H)
    (h : box n ⊆ box N) (x : Word X N) (y : Word B N) (hy : padMass κ x y ≠ 0) :
    H (a.patch (project h y) (weave x y)) = H x := by
  refine hH _ _ (funext fun i => ?_) (fun i hi => ?_)
  · change b i.val (a.patch _ _ i) = b i.val (x i)
    by_cases hi : i.val ∈ domain n
    · rw [Padding.patch,dite_eq_left hi]
      exact a.recover i.val (x i) (y i) fun e => hy (prod_eq_zero (mem_univ i) e)
    rw [Padding.patch,dite_eq_right hi]
    rfl
  rw [Padding.patch,dite_eq_right hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
