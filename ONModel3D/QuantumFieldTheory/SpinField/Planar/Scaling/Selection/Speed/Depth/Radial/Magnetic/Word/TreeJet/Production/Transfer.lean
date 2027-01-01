module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Obtain the conditional predictor estimate with arbitrary exponential accuracy for all of the selected rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {m t H : ℕ} {K : Channel (width m) A} {S : Finset Site} {u : Site}
variable {l : Filter ℕ} {N : ℕ → ℕ} {k B j : ℕ} {α δ r M : ℝ}

theorem Production.transferable (h : Production l N K U)
    (B k : ℕ) (ha : 0 < α) (hd : 0 < δ) (hd' : δ ≤ 1/2) (M : ℝ) :
    ∀ᶠ a in late l N, ∀ h : Baseline U a.1 (-(a.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
      ∀ S, Transferable K B a.2 k (Arm.test α k a.2) δ (exp (-M*a.2)) (table h S x) := by
  obtain ⟨C,hC,hb⟩ := h.broad k 2 B
  let D := max C M
  have hD := hC.trans_le (le_max_left C M)
  obtain ⟨p,hp⟩ := exponent k ha hd D
  obtain ⟨L,hL⟩ := precision D k
  have hs := later_iff.mpr (h.sparse k (p+2) B 1 zero_lt_one)
  have ht := later_iff.mpr (h.variation L B)
  have hm := eventually_all_finset (range (k+1)) |>.mpr
    (fun i _ => later_iff.mpr (h.split i 1 L B le_rfl))
  filter_upwards [later_iff.mpr hb,hs,ht,hm,late_high.eventually hp,
    late_high.eventually hL,late_high.eventually (large_price hD)] with
    w h₁ h₂ h₃ h₄ h₅ h₆ h₇ hw x hx S I J _ _ t H u a P V ho
  let Q := table hw S x
  let R := channel K a
  have broad {Y : Type} [Fintype Y] (W : Kernel (↥S → A) Y) :
      Q.price W k 2 ≤ exp (D*w.2) := by
    rw [show Q = table hw S x from rfl,table_price]
    exact (h₁ x hx S ho.window W.prob W.privateLaw).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)))
  have sparse {Y : Type} [Fintype Y] (W : Kernel (↥S → A) Y)
      (hs : ∃ n ≤ B*w.2, Survey.Sensed K (w.2^B) n W.prob) :
      Q.price W k (p+2) ≤ exp w.2 := by
    obtain ⟨n,hn,he⟩ := hs
    rw [show Q = table hw S x from rfl,table_price]
    simpa only [one_mul] using h₂ x hx S ho.window W.prob n hn he
  refine le_trans (Q.accurate R P V hd hd' h₇ (exp_pos _).le (test_le ha k _)
    (broad _) (broad _) (sparse _ ho.annulus) (sparse _ ho.inner) h₅ ?_ ?_) ?_
  · rw [show Q = table hw S x from rfl,show R = channel K a from rfl,variation_eq]
    exact (h₃ t H u ho.height ho.depth ho.size ho.position S ho.window a
      P.prob V.prob ho.sides).trans h₆.2
  · refine (cost_le hw x a P V (exp_pos _).le (test_le ha k _) _).trans
      ((sum_le_sum fun i hi => ?_).trans h₆.1)
    exact h₄ i hi x hx t H u ho.height ho.depth ho.size ho.position S ho.window a
      P.prob V.prob ho.sides
  · rw [← exp_neg,neg_mul,exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
