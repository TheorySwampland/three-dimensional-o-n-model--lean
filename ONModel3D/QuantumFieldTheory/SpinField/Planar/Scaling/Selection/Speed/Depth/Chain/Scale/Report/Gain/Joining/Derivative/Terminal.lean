module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Disclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Inspection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Output

/-! A uniform terminal test on the complete private table controls the actual output law. The finitely many radii below the test threshold are absorbed at cost two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Reference Carrier
open Meet.Reading (project)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Real (exp)
open scoped Classical

variable {A B U : Type} [Fintype A] [Fintype U] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {m : ℕ} {d D : ℝ}

open Joining.Projection (Bounds historyLaw Certified costAt)
open History (Stage)

def Final (hp : ∀ S x, 0 < entries p S x) (K : Word A m → Law U) (b : U → B)
    (L : ℕ) (d D : ℝ) : Prop :=
  ∀ {w n N}, 3*w ≤ 2*n → 4 ≤ n → L ≤ n → n ≤ N →
    Deep (historyLaw hp K N).mass (Shield.coarse (b ∘ Prod.snd)) 0 w n (costAt d D n)

theorem annular (hd : 0 < d) (hD : 0 < D) (L : ℕ) :
    ∃ C > (0:ℝ), ∀ {A U B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Fintype U] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      {m : ℕ} {p : Letters A} {q : Letters B} {hp : ∀ S x, 0 < entries p S x}
      {hq : ∀ S x, 0 < entries q S x} {a : Bounds} {H : Word A m → Law B}
      {K : Word A m → Law U} {b : U → B} {l : List (Stage (Word A m × U))},
      Certified a hp hq H K b l → Final hp K b L d D → Passage.Annular q (d/2) C := by
  obtain ⟨R,hR,hr⟩ := Carrier.power_decay 3 hd
  let C := max (D*R) (2*exp (d/2*L))
  refine ⟨C,lt_max_of_lt_left (mul_pos hD hR),?_⟩
  intro A U B _ _ _ _ _ _ _ m p q hp hq a H K b l h hfinal w n N hw hn hN
  have hu : Passage.Presents (historyLaw hp K N).mass (fun x => (b ∘ Prod.snd) ∘ x) q :=
    (Joining.Projection.reports h.reports h.output N).mean
  by_cases hL : L ≤ n
  · refine (Derivative.splice hq hu (by omega : w ≤ n) hN (.inr (hfinal hw hn hL hN))).trans ?_
    rw [costAt,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hr _ (Nat.cast_nonneg n)) hD.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)
  refine Derivative.splice hq hu (by omega) hN (.inl ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
  rw [mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_right zero_le_two (Real.one_le_exp (by
    have h₀ : (n:ℝ) ≤ L := Nat.cast_le.mpr (by omega)
    linarith only [mul_le_mul_of_nonneg_left h₀ hd.le]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
