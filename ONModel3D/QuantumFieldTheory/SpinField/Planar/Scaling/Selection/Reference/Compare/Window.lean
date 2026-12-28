module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping.Rate
import Mathlib.Tactic.Ring

/-! Turn local comparisons at discounted peaks into uniform control of the whole reporting window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Filter Real Meet Residue.Sheet
open scoped Topology

variable {ι X : Type*} [NormedAddCommGroup X] {l : Filter ι}
    {w r : ι → ℝ} {u D : ι → ℤ → ℝ} {y : ι → ℤ → X} {m : ℕ}

def Cost (l : Filter ι) (w r : ι → ℝ) (u : ι → ℤ → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ n in l, ∀ j : ℤ, (j.natAbs:ℝ) ≤ r n → (u n j)^2 ≤ C * w n

theorem Cost.power (h : Cost l w r u) (hw : ∀ᶠ n in l, 0 ≤ w n)
    (x : ι → X) (m : ℕ) : Envelope l r (scale x w m) (fun n j => u n j ^ (2*m)) := by
  intro δ hδ
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C^m,pow_pos hC _,?_⟩
  filter_upwards [hw,hc] with n hn hu j hj
  have hh := pow_le_pow_left₀ (sq_nonneg _) (hu j hj) m
  rw [mul_pow] at hh
  rw [pow_mul]
  refine hh.trans ?_
  have hle : w n ^ m ≤ scale x w m n := le_add_of_nonneg_left (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hle (pow_pos hC _).le).trans
    (le_mul_of_one_le_right (mul_nonneg (pow_pos hC _).le ((pow_nonneg hn _).trans hle))
      (one_le_exp_iff.mpr (mul_nonneg hδ.le (Nat.cast_nonneg _))))

theorem compare (h : Local l r y u D m) (hc : Cost l w r u) (hw : ∀ᶠ n in l, 0 ≤ w n) :
    Envelope l r (scale (fun s => y s 0) w m) D := by
  have hu := hc.power hw (fun s => y s 0) m
  have hy := h.propagate (hw.mono fun _ hs => le_add_of_nonneg_right (pow_nonneg hs _)) hu
  intro δ hδ
  obtain ⟨K,hK,hk⟩ := h.distance
  obtain ⟨C,hC,hc'⟩ := hy δ hδ
  obtain ⟨B,hB,hb⟩ := hu δ hδ
  refine ⟨K*(C+B),by positivity,?_⟩
  filter_upwards [hk,hc',hb] with n hn hp hq j hj
  exact (hn j hj).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (hp j hj) (hq j hj)) hK.le).trans_eq (by unfold scale; ring))

/-- The high moment distance can depend on the moment order and the size
of the tested window. Both the detector and the speed are fixed. -/
def Recovers (l : Filter ι) (r : ι → ℝ) (y : ι → ℤ → X)
    (u D : ι → ℤ → ℝ) (m : ℕ) : Prop :=
  ∃ (γ : ℝ) (e : Point r → ℝ) (d : ι → ℤ → ℝ),
    Response (comap (fun p : Point r => p.1) l) γ (floorAt u m) e
      (readAt d) (readAt D) (readAt y)

theorem Recovers.envelope (h : Recovers l r y u D m)
    (hc : Cost l w r u) (hw : ∀ᶠ n in l, 0 ≤ w n) :
    Envelope l r (scale (fun s => y s 0) w m) D := by
  obtain ⟨_,_,_,he⟩ := h
  exact compare (local_of_response he) hc hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
