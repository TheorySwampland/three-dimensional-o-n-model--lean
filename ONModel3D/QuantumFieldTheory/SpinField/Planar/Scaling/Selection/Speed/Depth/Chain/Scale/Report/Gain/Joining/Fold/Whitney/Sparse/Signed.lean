module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Comparison

/-! A single finite signed law represents every bounded test of the same terminal observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}

def signed (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (i : ℤ) (x : X) (k : ℕ)
    (F : Kernel (↥S → A) I) (a : I) :=
  WordJet.read k (evaluate U s i x F a)

def distance (U : ℤ → Reference.Expansion ℕ A X) (s s' : ℕ) (i : ℤ) (x x' : X) (k : ℕ)
    (F : Kernel (↥S → A) I) :=
  gap (signed U s i x k F) (signed U s' i x' k F)

theorem paired (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (i : ℤ) (x : X) (k : ℕ)
    (F : Kernel (↥S → A) I) (g : I → ℝ) :
    ∑ a, g a * signed U s i x k F a = WordJet.read k (Profile.test U s i (average F g) x) := by
  simp only [signed,WordJet.read,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [Toll.test_coeff]
  simp only [Profile.test,map_sum,coeff_C_mul,Profile.ray,coeff_mk]

theorem pairing (U : ℤ → Reference.Expansion ℕ A X) (s s' : ℕ) (i : ℤ) (x x' : X) (k : ℕ)
    (F : Kernel (↥S → A) I) (g : I → ℝ) :
    WordJet.read k (Profile.test U s i (average F g) x) -
      WordJet.read k (Profile.test U s' i (average F g) x') =
      ∑ a, g a * (signed U s i x k F a - signed U s' i x' k F a) := by
  rw [← paired,← paired,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (mul_sub ..).symm

theorem evaluate_le (F : Kernel (↥S → A) I) {g : I → ℝ} (hg : ∀ a, |g a| ≤ 1) :
    |WordJet.read k (Profile.test U s i (average F g) x) -
      WordJet.read k (Profile.test U s' i (average F g) x')| ≤ distance U s s' i x x' k F := by
  rw [pairing]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg a)

theorem contract (F : Kernel (↥S → A) I)
    (h : ∀ f : (↥S → A) → ℝ, (∀ y, |f y| ≤ 1) →
      |WordJet.read k (Profile.test U s i f x) -
        WordJet.read k (Profile.test U s' i f x')| ≤ ε) :
    distance U s s' i x x' k F ≤ ε := by
  let v a := signed U s i x k F a - signed U s' i x' k F a
  let g a := if 0 ≤ v a then (1:ℝ) else -1
  have hm (a) : |v a| = g a * v a := by
    unfold g
    split
    · next ha => rw [abs_of_nonneg ha,one_mul]
    · next ha => rw [abs_of_neg (lt_of_not_ge ha),neg_one_mul]
  have hh := h (average F g) (Latent.average_bound F (fun _ => by unfold g; split <;> simp))
  rw [pairing] at hh
  exact (sum_congr rfl fun a _ => hm a).trans_le ((le_abs_self _).trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
