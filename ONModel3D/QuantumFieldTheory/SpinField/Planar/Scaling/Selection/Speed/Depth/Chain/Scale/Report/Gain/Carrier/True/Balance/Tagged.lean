module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Deliver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Tape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Separation

/-! A deterministic output of the full history is a reporting level.
Its augmented sum is the original finite expectation. -/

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

variable {X A : Type} [Fintype X] [Fintype A] {m n N L : ℕ} {b : X → A}
    {D : Sensor X 0 L} {O : Sensor A 0 L} {ν : ProbabilityMeasure Ω}

theorem Reads.surjective (h : Reads D O b) : Function.Surjective b :=
  (Image.of_mean (u := b) (h (Stress.Fixed.exterior 0) 0)).surj

def Reads.level (h : Reads D O b) : Level X A where
  prob := output b
  nonneg := h.under.nonneg
  total := h.under.total
  reached y := by
    obtain ⟨x,rfl⟩ := h.surjective y
    exact ⟨x,by simp [output]⟩

theorem Reads.through (h : Reads D O b) : Ladder.through D (fun _ => h.level) = O := by
  have he : (Ladder.through D (fun _ => h.level)).read = O.read := by
    funext σ i
    exact UniqueCFT.Report.Law.ext (funext fun a => (h.under.read σ i a).symm)
  generalize Ladder.through D (fun _ => h.level) = P at *
  cases P
  cases O
  cases he
  rfl

theorem Reads.joint (h : Reads D O b) (ν : ProbabilityMeasure Ω) (x : Word X N) (y : Word A N) :
    Ladder.joint D (fun _ => h.level) ν (weave x y) =
      (field ν D (box N)).mass x * (if b ∘ x = y then 1 else 0) := by
  rw [← output_prod]
  simp only [Ladder.joint,Ladder.cellLaw,Reads.level,weave,prod_mul_distrib,integral_mul_const]
  rfl

theorem Reads.sum (h : Reads D O b) (ν : ProbabilityMeasure Ω) (F : Table X A N → ℝ) :
    ∑ z : Table X A N, Ladder.joint D (fun _ => h.level) ν z * F z =
      (field ν D (box N)).mean (fun x => F (weave x (b ∘ x))) := by
  rw [← Equiv.sum_comp (unpair (box N) X A).symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  change ∑ y : Word A N, Ladder.joint D (fun _ => h.level) ν (weave x y) * F (weave x y) = _
  simp [h.joint]

def terminal (b : X → A) (x : Word X N) : Word A N := b ∘ x

def innerOutput (b : X → A) (h : box n ⊆ box N) (x : Word X N) : Word A n :=
  project h (terminal b x)

/-- A test can use every output and the hidden records outside the smaller region. -/
def Exterior (b : X → A) (n : ℕ) (H : Word X N → ℝ) : Prop :=
  ∀ x y, terminal b x = terminal b y →
    (∀ i : ↥(box N), i.val ∉ domain n → x i = y i) → H x = H y

def patch (hb : Function.Surjective b) (η : Word A n) (z : Table X A N) : Word X N := fun i =>
  if hi : i.val ∈ domain n then
    (hb (η ⟨i.val,Critical.Cut.box_subset (Nat.sub_le n 4) hi⟩)).choose
  else (z i).1

omit [Fintype X] [Fintype A] in
theorem patch_reads (hb : Function.Surjective b) (η : Word A n) (H : Word X N → ℝ) :
    ReadsOn (fun i : ↥(box N) => ¬ i.val ∈ (domain n : Set Site))
      (fun z => H (patch hb η z)) := by
  intro x y he
  refine congrArg H (funext fun i => ?_)
  by_cases hi : i.val ∈ domain n
  · simp only [patch,dite_eq_left hi]
  simp only [patch,dite_eq_right hi,he i hi]

omit [Fintype X] [Fintype A] in
theorem Exterior.patch_eq {H : Word X N → ℝ} (hH : Exterior b n H) (hb : Function.Surjective b)
    (h : box n ⊆ box N) (x : Word X N) :
    H (patch hb (innerOutput b h x) (weave x (b ∘ x))) = H x := by
  refine hH _ _ (funext fun i => ?_) (fun i hi => ?_)
  · change b (patch _ _ _ i) = b (x i)
    by_cases hi : i.val ∈ domain n
    · rw [patch,dite_eq_left hi]
      exact (hb _).choose_spec
    rw [patch,dite_eq_right hi]
    rfl
  rw [patch,dite_eq_right hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
