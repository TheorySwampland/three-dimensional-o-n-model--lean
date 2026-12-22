module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Sample

/-! Removing a labelled occurrence. The sum retains the order of the
remaining list, without requiring decidable equality of the labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open StatisticalMechanics.PhaseDiagram Bridge.Arm
open XY (evaluation)

variable {α : Type}

def cut : List α → (α → List α → ℝ) → ℝ
  | [], _ => 0
  | a::P, F => F a P + cut P fun b Q => F b (a::Q)

@[simp] theorem cut_nil (F : α → List α → ℝ) : cut [] F = 0 := rfl

theorem cut_cons (a : α) (P : List α) (F : α → List α → ℝ) :
    cut (a::P) F = F a P + cut P (fun b Q => F b (a::Q)) := rfl

theorem cut_congr {L : List α} {F G : α → List α → ℝ}
    (h : ∀ a P, L.Perm (a::P) → F a P = G a P) : cut L F = cut L G := by
  induction L generalizing F G with
  | nil => rfl
  | cons a L ih =>
    rw [cut_cons, cut_cons, h _ _ (.refl _)]
    exact congrArg (_ + ·) (ih fun b P hp =>
      h b (a::P) ((hp.cons a).trans (.swap _ _ _)))

theorem cut_bound {L : List α} {F : α → List α → ℝ} {C : ℝ}
    (h : ∀ a P, L.Perm (a::P) → F a P ≤ C) : cut L F ≤ L.length * C := by
  induction L generalizing F with
  | nil => simp
  | cons a L ih =>
    rw [cut_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ C]
    exact add_le_add (h _ _ (.refl _)) (ih fun b P hp =>
      h b (a::P) ((hp.cons a).trans (.swap _ _ _)))

theorem leg_cut (P : List α) (f : α → ℝ) :
    legSum P f = cut P (fun a _ => f a) := by
  induction P with
  | nil => rfl
  | cons a P ih => rw [legSum_cons, cut_cons, ih]

theorem labels_append (P N : List Site) : labels (P++N) = labels P * labels N := by
  simp [labels]

theorem label_remove {L R : List Site} {w : Site} (h : L.Perm (w::R)) :
    labels L = evaluation w * labels R :=
  (h.map evaluation).prod_eq

theorem avg_cut (s : ℕ) (a : Slot) (L : List α) (F : Site → α → List α → ℝ) :
    avg s a (fun x => cut L (F x)) = cut L (fun b P => avg s a fun x => F x b P) := by
  induction L generalizing F with
  | nil => simp
  | cons b L ih => simp only [cut_cons, avg_add, ih]

theorem sample_cut (s : ℕ) (P : List Slot) (L : List α) (F : List Site → α → List α → ℝ) :
    sample s P (fun p => cut L (F p)) = cut L (fun b N => sample s P fun p => F p b N) := by
  induction L generalizing F with
  | nil => simp
  | cons b L ih => simp only [cut_cons, sample_add, ih]

theorem cut_sample (s : ℕ) (P : List Slot) (F : Site → List Site → ℝ) :
    sample s P (fun p => cut p F) =
      cut P (fun a Q => avg s a fun x => sample s Q (F x)) := by
  induction P generalizing F with
  | nil => rfl
  | cons a P ih =>
    simp only [sample_cons, cut_cons, sample_add, avg_add, ih, avg_cut]
    exact congrArg (_ + ·) (cut_congr fun b Q _ => avg_comm s a b
      (fun x y => sample s Q fun q => F y (x::q)))

theorem cut_factor (s : ℕ) (P : List Slot) (f : Site → ℝ) (g : List Site → ℝ) :
    sample s P (fun p => cut p (fun x q => f x * g q)) =
      cut P (fun a Q => avg s a f * sample s Q g) := by
  rw [cut_sample]
  simp only [mul_sample, avg_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
end
