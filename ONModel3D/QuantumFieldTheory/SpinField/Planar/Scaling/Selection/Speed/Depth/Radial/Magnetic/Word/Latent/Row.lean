module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Gate

/-! A uniform error against cylinder probes gives the desired row in every representation of the same data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent

open Critical Reference Finset PowerSeries WordJet
open Magnetic.Word.Profile (test unitSeries base)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Cross (Push)
open Magnetic.Word.Random (Kernel)
open Meet.Reading (project)
open scoped Classical

variable {A X I : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S T : Finset Site} {U : ℤ → Reference.Expansion ℕ A X}
    {s d k N : ℕ} {n : ℤ} {x : X}

open Magnetic.Word.Survey (Sheet innerSheet push_project)
open Magnetic.Word.Screen (On Tied)
variable {Ω : Type} [Fintype Ω] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : Ω → Sheet N A} {b : Ω → I} {q : Letters A} {p : Ω → ℝ}
    {F : Kernel (↥S → A) I} {a : S ⊆ box (2*N)} {d₀ : I → Direction} {δ : ℝ}


def Approx (q : Letters A) (F : Kernel (↥S → A) I)
    (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X)
    (d₀ : I → Direction) (k : ℕ) (δ : ℝ) :=
  ∀ d ≤ k, ∀ g : I → ℝ, (∀ i, |g i| ≤ 1) →
    |(∑ y, entries q S y * average F (fun i => g i * coeff d (d₀ i)) y) -
      ∑ y, average F g y * U n S y s d (fun _ => x)| ≤ δ

theorem Gate.row (h : Gate p f b q a F) (hu : Consistent U)
    (he : Approx q F U s n x d₀ k δ) :
    Screen.Row p b (d₀ ∘ b) f q (U n) s x k δ := by
  refine ⟨fun y z hy => congrArg d₀ hy,?_⟩
  intro d hd g hg hn
  have hr : Cross.Reads b g := hg
  obtain ⟨G,rfl,hG⟩ := hr.extend (P := fun t => |t| ≤ 1) (by norm_num) hn
  refine ⟨average F G ∘ project a,fun y => average_bound F hG _,?_,h.fixed G⟩
  have hh := h.read (fun i => G i * coeff d (d₀ i))
  have ht := hu s n d x a (average F G)
  specialize he d hd G hG
  rw [← hh,ht] at he
  exact he

omit [MeasurableSingletonClass A] in
theorem exact_approx (hu : Reads (entries q S) U s n) (hq : ∀ y, 0 < entries q S y)
    (F : Kernel (↥S → A) I) (x : X) (k : ℕ) :
    Approx q F U s n x (density F U s n x) k 0 := by
  intro d _ g _
  rw [abs_nonpos_iff,sub_eq_zero]
  simp only [average,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he := Probe.read hu hq (fun y => F.mass y i) (fun y => F.nonneg ..) d x
  rw [hu] at he
  have hv (y) : entries q S y * F.mass y i * (U n S y s d (fun _ => x) / entries q S y) =
      F.mass y i * U n S y s d (fun _ => x) := by field_simp [(hq y).ne']
  simp_rw [hv] at he
  refine Eq.trans ?_ ((congrArg (g i * ·) he.symm).trans ?_)
  · rw [sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold density; ring
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
