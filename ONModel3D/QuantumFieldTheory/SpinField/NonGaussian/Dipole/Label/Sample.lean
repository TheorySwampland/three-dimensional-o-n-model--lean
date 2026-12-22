module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Independent labelled ordinary ends in a dipole exchange. A magnetic
window samples a uniform translate of the lattice cube. A fixed end
does not participate in the averaging, even if its location coincides
with a sample from a different end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open StatisticalMechanics.PhaseDiagram

inductive Slot where
  | fixed (x : Site)
  | window (p : Site)

def avg (s : ℕ) : Slot → (Site → ℝ) → ℝ
  | .fixed x, f => f x
  | .window p, f => (∑ z ∈ box s, f (p+z)) / (box s).card

def sample (s : ℕ) : List Slot → (List Site → ℝ) → ℝ
  | [], F => F []
  | a::L, F => avg s a fun x => sample s L fun l => F (x::l)

variable {s : ℕ} {a b : Slot} {P N : List Slot}

@[simp] theorem avg_fixed (s : ℕ) (x : Site) (f : Site → ℝ) :
    avg s (.fixed x) f = f x := rfl

theorem avg_window (s : ℕ) (p : Site) (f : Site → ℝ) :
    avg s (.window p) f = (∑ z ∈ box s, f (p+z)) / (box s).card := rfl

theorem volume_pos (s : ℕ) : 0 < ((box s).card : ℝ) := by rw [Pressure.box_card]; positivity

@[simp] theorem avg_const (s : ℕ) (a : Slot) (c : ℝ) : avg s a (fun _ => c) = c := by
  cases a with
  | fixed => rfl
  | window =>
    rw [avg_window, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (volume_pos s).ne']

theorem avg_add (s : ℕ) (a : Slot) (f g : Site → ℝ) :
    avg s a (fun x => f x + g x) = avg s a f + avg s a g := by
  cases a <;> simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_mul (s : ℕ) (a : Slot) (f : Site → ℝ) (c : ℝ) :
    avg s a (fun x => f x * c) = avg s a f * c := by
  cases a <;> simp only [avg, ← Finset.sum_mul, div_mul_eq_mul_div]

theorem mul_avg (s : ℕ) (a : Slot) (c : ℝ) (f : Site → ℝ) :
    avg s a (fun x => c * f x) = c * avg s a f := by
  cases a <;> simp only [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_mono {f g : Site → ℝ} (h : ∀ x, f x ≤ g x) :
    avg s a f ≤ avg s a g := by
  cases a with
  | fixed => exact h _
  | window =>
    rw [avg_window, avg_window]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (volume_pos s).le

theorem avg_nonneg {f : Site → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg s a f :=
  (avg_const s a 0).symm.trans_le (avg_mono h)

theorem avg_comm (s : ℕ) (a b : Slot) (f : Site → Site → ℝ) :
    avg s a (fun x => avg s b (f x)) = avg s b (fun y => avg s a fun x => f x y) := by
  cases a with
  | fixed => rfl
  | window =>
    cases b with
    | fixed => rfl
    | window =>
      simp only [avg_window, ← Finset.sum_div]
      rw [Finset.sum_comm]

@[simp] theorem sample_nil (s : ℕ) (F : List Site → ℝ) : sample s [] F = F [] := rfl

theorem sample_cons (s : ℕ) (a : Slot) (P : List Slot) (F : List Site → ℝ) :
    sample s (a::P) F = avg s a fun x => sample s P fun p => F (x::p) := rfl

@[simp] theorem sample_const (s : ℕ) (P : List Slot) (c : ℝ) :
    sample s P (fun _ => c) = c := by
  induction P with
  | nil => rfl
  | cons a P ih => simp only [sample_cons, ih, avg_const]

theorem sample_add (s : ℕ) (P : List Slot) (F G : List Site → ℝ) :
    sample s P (fun p => F p + G p) = sample s P F + sample s P G := by
  induction P generalizing F G with
  | nil => rfl
  | cons a P ih => simp only [sample_cons, ih, avg_add]

theorem sample_mul (s : ℕ) (P : List Slot) (F : List Site → ℝ) (c : ℝ) :
    sample s P (fun p => F p * c) = sample s P F * c := by
  induction P generalizing F with
  | nil => rfl
  | cons a P ih => simp only [sample_cons, ih, avg_mul]

theorem mul_sample (s : ℕ) (P : List Slot) (c : ℝ) (F : List Site → ℝ) :
    sample s P (fun p => c * F p) = c * sample s P F := by
  induction P generalizing F with
  | nil => rfl
  | cons a P ih => simp only [sample_cons, ih, mul_avg]

theorem sample_mono {F G : List Site → ℝ} (h : ∀ p, F p ≤ G p) :
    sample s P F ≤ sample s P G := by
  induction P generalizing F G with
  | nil => exact h _
  | cons a P ih => exact avg_mono (fun _ => ih fun _ => h _)

theorem sample_nonneg {F : List Site → ℝ} (h : ∀ p, 0 ≤ F p) : 0 ≤ sample s P F :=
  (sample_const s P 0).symm.trans_le (sample_mono h)

theorem avg_sample (s : ℕ) (a : Slot) (P : List Slot) (F : Site → List Site → ℝ) :
    avg s a (fun x => sample s P (F x)) = sample s P (fun p => avg s a fun x => F x p) := by
  induction P generalizing F with
  | nil => rfl
  | cons b P ih =>
    simp only [sample_cons]
    rw [avg_comm]
    simp only [ih]

theorem sample_comm (s : ℕ) (P N : List Slot) (F : List Site → List Site → ℝ) :
    sample s P (fun p => sample s N (F p)) = sample s N fun n => sample s P fun p => F p n := by
  induction P generalizing F with
  | nil => rfl
  | cons a P ih =>
    simp only [sample_cons, ih]
    rw [avg_sample]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
end
