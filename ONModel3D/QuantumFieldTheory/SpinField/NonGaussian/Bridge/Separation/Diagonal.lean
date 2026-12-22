module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Average
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Energy

/-! A uniform diagonal bound for the shell tests of a normalized
background kernel, as used in xy-threshold/separation.md (12). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter
open scoped Topology

structure Column (G : Site → ℝ) (k : Site → Site → ℝ) (r : Site → ℝ) (C : ℝ) : Prop where
  pos : ∀ x, 0 < G x
  bounded : ∀ x, G x ≤ 1
  symm : ∀ x, G (-x) = G x
  zero : Tendsto G cofinite (𝓝 0)
  shift : ∀ x, Tendsto (fun y => G (y+x) / G y) cofinite (𝓝 1)
  constant : 0 < C
  nonneg : ∀ x y, 0 ≤ k x y
  row : ∀ x, k 0 x ≤ C
  limit : ∀ x, 0 ≤ r x ∧ r x ≤ C
  close : ∀ x, |r x - 1| ≤ C * G x
  localize : ∀ x y, k x y ≤ G (y-x) / G y + C * G x

variable {G : Site → ℝ} {k : Site → Site → ℝ} {r : Site → ℝ} {C : ℝ}

theorem Shells.add (S : Shells G) (n : ℕ) (f g : Site → ℝ) :
    S.avg n (fun x => f x + g x) = S.avg n f + S.avg n g := by
  simp only [Shells.avg,mul_add,Finset.sum_add_distrib]

theorem Shells.transpose (S : Shells G) (n : ℕ) (f : Site → Site → ℝ) :
    S.avg n (fun x => S.avg n (fun y => f y x)) = S.avg n (fun x => S.avg n (f x)) := by
  simp only [Shells.avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Column.diagonal (h : Column G k r C) (S : Shells G) :
    ∃ D : ℝ, ∀ n, pair (energy k r) (S.avg n) (S.avg n) ≤ D := by
  obtain ⟨A,_,ha⟩ := S.translated
  have hc := h.constant
  refine ⟨C + 2 * (C^2 * ((A+C) + (A+C))),fun n => ?_⟩
  have hu : S.avg n (fun x => S.avg n (k x)) ≤ A + C := by
    refine S.upper n fun x hx => ?_
    have hi : S.avg n (k x) ≤ S.avg n (fun y => G (y-x) / G y + C * G x) :=
      (S.finite n).mono (h.localize x)
    rw [S.add,S.constant] at hi
    exact hi.trans (add_le_add (ha n x hx) (mul_le_of_le_one_right hc.le (h.bounded x)))
  have hh (x y : Site) : k 0 x * k x y * r y ≤ C^2 * k x y := by
    have hp := h.nonneg x y
    calc
      _ ≤ C * k x y * C := mul_le_mul
        (mul_le_mul_of_nonneg_right (h.row _) hp) (h.limit y).2 (h.limit y).1 (by positivity)
      _ = _ := by ring
  have hb (x y : Site) : energy k r x y ≤ C + (2*C^2) * (k x y + k y x) := by
    have hp (a b : Site) : 0 ≤ k 0 a * k a b * r b :=
      mul_nonneg (mul_nonneg (h.nonneg _ _) (h.nonneg _ _)) (h.limit _).1
    have hq (a : Site) := mul_nonneg (h.nonneg 0 a) (h.limit a).1
    unfold energy
    linarith only [order_le (hp x y) (hp y x),hh x y,hh y x,hq x,hq y,(h.limit 0).2]
  have he : pair (energy k r) (S.avg n) (S.avg n) ≤
      S.avg n (fun x => S.avg n (fun y => C + (2*C^2) * (k x y + k y x))) :=
    (S.finite n).mono fun x => (S.finite n).mono (hb x)
  refine he.trans ?_
  simp only [S.add,S.scaled,S.constant]
  rw [S.transpose n k]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg C)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
