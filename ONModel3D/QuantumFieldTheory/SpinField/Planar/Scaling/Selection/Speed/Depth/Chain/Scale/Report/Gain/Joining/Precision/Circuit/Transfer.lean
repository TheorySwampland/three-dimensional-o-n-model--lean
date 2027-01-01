module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Remainder

/-! Preserve the same local label bound when each support chooses a representative before registration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Register (Packet size constant)
open Draw (Marked Mark output price price_nonneg)
open Cluster (Budget)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n : ℕ} {y : Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}
    {S : Finset Marked} {w : Marked → ℝ}
open Draw (choices)
variable {A E : Finset Site → Type} [∀ X, Fintype (A X)]
    [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]
    {D₀ D₁ : Finset (Finset Site)} {r L Z δ : ℝ}
    {f g : ∀ X, A X → E X}

structure Transfer (m : ℕ) (H C r L q δ Z : ℝ) (D₀ D₁ : Finset (Finset Site))
    (f g : ∀ X, A X → E X) : Prop where
  bound : ∀ t, 0 ≤ t → t ≤ δ → Fast.On q D₀ f t → ∀ Y ∈ D₁,
    ∃ a : A Y → E Y, ∃ b : Marked → A Y → E Y,
      g Y = a + ∑ p ∈ choices m H D₀ Y, Draw.price p.1 • b p ∧
      (Y.card ≠ 1 → a = 0) ∧
      (Y.card = 1 → Activity.size a ≤ r/4*t + L*Z) ∧
      ∀ p ∈ choices m H D₀ Y, Activity.size (b p) ≤
        Cluster.price q C (size p.1) p.1.card * t^(Fast.order p.1)

theorem Transfer.next (h : Transfer m H C r L q δ Z D₀ D₁ f g)
    (hH : 0 ≤ H) (hm : 54*H ≤ width m)
    (hb : Budget (constant m H) C (r/4) q) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (hδ : δ ≤ (q^6)⁻¹) (ht : 0 ≤ t) (hs : t ≤ δ) (hf : Fast.On q D₀ f t) :
    Fast.On q D₁ g (r/2*t + L*Z) := by
  intro Y hy
  obtain ⟨a,b,he,ha,hb',hu⟩ := h.bound t ht hs hf Y hy
  rw [he]
  refine (Fast.weighted_add ..).trans ?_
  refine (add_le_add (Fast.weighted_single ha (add_nonneg (mul_nonneg hb.target.le ht)
    (mul_nonneg hL hZ)) hb') (weighted_choices hH hm hb ht
      (Fast.small_cost hb.one (hs.trans hδ)) b hu)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
