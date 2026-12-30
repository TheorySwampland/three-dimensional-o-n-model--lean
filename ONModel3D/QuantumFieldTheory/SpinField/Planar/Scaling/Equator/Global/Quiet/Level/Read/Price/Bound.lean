module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Price.Sum
import Mathlib.Tactic.Linarith

/-! A uniform charge comparison on any exactly dual inward
approximation. The cost of the slit depends on its number of
levels. The cost of the omitted caps is added separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price

open Set Metric Strong Strong.Opening Mix Cut Real
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {N A B : Set ℂ} {c : ℂ} {d b s t C E : ℝ} {k l : ℕ}

local notation "M" => planeNet G.net

def Compared (G : Ground H) (k : ℕ) (b C E : ℝ) : Prop :=
  ∀ {N A B c d s t l} {g : Cut.Chart N c d b k} (u : View g s t),
    IsOpen A → A ⊆ closedBall c (d/4) → Disjoint N A →
    IsOpen B → ball c (2*d) ⊆ B → DualAt (planeNet G.net) B →
    DualAt (planeNet G.net) (bed N c d s) → 22*d < 2^(l:ℕ)*t →
    ∀ J : ℝ, 0 ≤ J → (∀ i, frameCharge G.vacuum (planeNet G.net) u.rest
      (u.window i) (u.piece i) ≤ ENNReal.ofReal J) →
    ∀ a L : ℝ, 1 ≤ a → E*(1+(l:ℝ))+L ≤ a^2 →
    ∀ F, Factor F → F ≤ planeNet G.net A →
    ∀ Y ∈ (planeNet G.net B).commutant, ∀ K : ℝ, ‖Y‖ < K →
      gain F (planeNet G.net (bed N c d s)) (planeNet G.net (pool N c d s)) (Y G.vacuum) ≤
        (C*a^3 * ‖Y G.vacuum‖^2 + (3*K)^2 * (C*exp (-L))) + (k:ℝ) * (‖Y‖^2 * J)

theorem compared [TopologicalSpace.SeparableSpace H] (m : Seamless M) (hΩ : ‖G.vacuum‖ = 1)
    (h : Lift.Tested G.vacuum M) (k : ℕ) (b : ℝ) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧ Compared G k b C E := by
  obtain ⟨C,E,hC,hE,h₀⟩ := h (512*number k b)
  refine ⟨C,E,hC,hE,?_⟩
  intro N A B c d s t l g u hA ha he hB hb hD hN hl J hJ hj a L hu hL F hf hF Y hY K hK
  have hd := (g.separate u.inward.le ha he).symm
  have hi := h₀ hA (bed_open N c d s) u.opened hB (hd.mono_left subset_union_left)
    (hd.mono_left sdiff_subset) hN hD u.inside
    (g.carries ha he hb u.pos u.thin hl u.inward u.small) a L hu hL F hf hF Y hY K hK
  have ht := u.gain_cost m hΩ hA ha he hb hJ hj hf hF hY
  unfold gain at hi ht ⊢
  linarith only [hi,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price
end
