module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Price.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Price.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform estimate on every sufficiently small exactly dual
inward approximation. The cutoff controls the frame cost even
after a preparation with the largest permitted operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price

open Set Metric Strong Strong.Opening Mix Cut Real
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {b : ℝ} {k : ℕ}

local notation "M" => planeNet G.net

def Inward (G : Ground H) (k : ℕ) (b C : ℝ) : Prop :=
  ∀ {N A B c d}, Cut.Chart N c d b k →
    IsOpen A → A ⊆ closedBall c (d/4) → Disjoint N A →
    IsOpen B → ball c (2*d) ⊆ B → DualAt (planeNet G.net) B →
    ∀ s : ℝ, 1 ≤ s → ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ioc 0 δ,
    DualAt (planeNet G.net) (bed N c d h) →
    ∀ Y ∈ (planeNet G.net B).commutant, ‖Y‖ ≤ exp (4*(2*s)^16) →
    ∀ F, Factor F → F ≤ planeNet G.net A →
      s^6 * gain F (planeNet G.net (bed N c d h)) (planeNet G.net (pool N c d h))
        (Y G.vacuum) ≤ C * (s^30 * ‖Y G.vacuum‖^2 + 1)

theorem inward [TopologicalSpace.SeparableSpace H] (m : Seamless M) (hΩ : ‖G.vacuum‖ = 1)
    (h : Lift.Tested G.vacuum M) (hr : Refined.Rim.Small G) (k : ℕ) (hb : 0 < b) :
    ∃ L : ℝ, 1 ≤ L ∧ Inward G k b L := by
  obtain ⟨ε,D,he,hD,hm⟩ := hr
  obtain ⟨C,E,hC,hE,hg⟩ := compared m hΩ h k b
  obtain ⟨R,hR,hp⟩ := parameters hb hE he
  refine ⟨_,cost_one k hR hC hD,?_⟩
  intro N A B c d g hA ha hd hB hi hB' s hs
  obtain ⟨f⟩ := hp s hs d g.size
  have ht := f.pos
  refine ⟨b*f.t,mul_pos hb ht,?_⟩
  intro u hu hN Y hY hy F hf hF
  have hu' : u ≤ b*d := hu.2.trans (mul_le_mul_of_nonneg_left
    (by linarith only [f.fine,g.budget,ht]) hb.le)
  let v : View g u f.t := ⟨hu.1,hu.2,ht,f.fine,g.place hu.1.le hu'⟩
  have hj (i : ↥g.cross.points) :
      frameCharge G.vacuum M v.rest (v.window i) (v.piece i) ≤
        ENNReal.ofReal (D*exp (-(loss s))) := by
    rw [v.frame]
    refine (hm _ _ _ _ _ (v.mark i).edge (mul_pos hb g.size) (v.mark i).room
      (mul_pos (by norm_num) ht) f.room _ (v.mark i).shape).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left f.radical hD.le)
  refine absorb hs hR hC hD (norm_nonneg Y) hy ?_
  exact hg v hA ha hd hB hi hB' hN f.high _ (by positivity) hj _ _
    (one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hs)) f.test F hf hF Y hY _
    (by linarith only [hy,exp_pos (4*(2*s)^16)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price
end
