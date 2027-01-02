module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Weight.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Weight.Route
import Mathlib.Tactic.Positivity

/-! Convert the two normalized initial predictions and their common measured transitions into predictions of the original readings at the terminal ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Weight

open Filter Real WordJet
open Expense (Price)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k c : ℕ} {α C ε M K B η μ G h : ℝ} {p : Site}
    {w : Price ν m ε}

open Relay.Layout (Placed)
open TreeJet (Model Prediction)
attribute [local instance] Ring.finite

variable {σ δ D N₁ : ℝ}

def Controls (w : Price ν m ε) (k c P L₀ j : ℕ) (μ C G δ M N₁ σ D : ℝ) : Prop :=
    ∀ {d R l : ℕ} {h : ℝ},
      0 < R → R ≤ d → (d:ℝ) ≤ C*R → 1 ≤ h → h ≤ exp (L₀*(j:ℝ)) →
      (l:ℝ) ≤ (j:ℝ)^(P+1)*h → D*l ≤ R →
      let H := bound c L₀ G
      let η := exp (-target H δ*j)
      ∀ {A : Type} [Fintype A] {S : Finset Site} {Q : Model (↥S → A)}
        {p : Site} {N : ℕ} {Y : ∀ d, Placed m N (c*j) d p → Ring A S}
        {L : ℕ} {γ : ℝ}, 2 ≤ N → 0 < γ →
      Route.Available w Q Y k L γ η M N₁ →
      ∀ (u : Placed m N (c*j) l p) (v : Placed m N (c*j) R p),
      ∀ {X Z : Fin 2 → (↥S → A) → Direction} {f g : Fin 2 → (Y l u).Out → Direction},
      Trial Q k γ η (Y l u) X f (exp (G*j)) →
      Trial Q k γ η (Y l u) Z g (exp (G*j)) →
      let b := exp (μ*j)*(leg ν (width L*l)/leg ν (width L*d))
      (∀ i, (Y l u).charge.mass k γ (f i) ≤ (h^3)⁻¹*b) →
      (∀ i, (Y l u).charge.mass k γ (g i) ≤ b) →
      ∃ f' g' : Fin 2 → (Y R v).Out → Direction, ∀ i,
        Prediction Q k γ (Y R v).region (Y R v).kernel (X i) (f' i)
          (exp (H*j)) (exp (-δ*j)) ∧
        Prediction Q k γ (Y R v).region (Y R v).kernel (Z i) (g' i)
          (exp (H*j)) (exp (-δ*j)) ∧
        Wedge.area Q (Y R v).kernel k γ (f' i) (g' i) ≤
          exp (8*μ*j)*(h^3)⁻¹*(h/d)^σ + exp (-δ*j)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem result (w : Price ν m ε) (hσ : σ ∈ Set.Ioc (0:ℝ) 1) (hμ : 0 < μ)
    (hs : 4*ε*c ≤ μ/2) (hC : 0 < C) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hM : 1 ≤ M) (hcost : 18*M ≤ exp (ε*w.q))
    (hD : 16 ≤ D) (hlim : Estimate.Limit ν w.exponent σ k M N₁ (M*w.W) D)
    (P L₀ : ℕ) :
    ∀ᶠ j : ℕ in atTop, Controls w k c P L₀ j μ C G δ M N₁ σ D := by
  filter_upwards [budget (δ := δ) w hσ hμ hs hC hG k P L₀] with
    j hb d R l h hR hd hC' ho hv hl hD' H η A _ S Q p N Y L γ hN hγ s u v X Z f g hf hg b hF hZ
  obtain ⟨hK,he,hfee⟩ := hb hR hd hC' ho hv hl
  have h₀ := he.trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (Nat.cast_nonneg _)))
  have ha : initial ν L d j μ*unit ν L l = b := align w L d l j μ
  rw [← ha] at hF hZ
  obtain ⟨f',g',hf',hg',hw⟩ :=
    Route.weighted s hN hγ (exp_pos _).le hM hcost hD hlim u v hD'
      (one_le_pow₀ ho) (initial_pos w ..).le (initial_one w hμ.le hd L j) h₀ hf hg hF hZ
  exact ⟨f',g',fun i =>
    ⟨(hf'.tested i).mono (Set.Subset.refl _) hK he,
     (hg'.tested i).mono (Set.Subset.refl _) hK he,
     (hw i).trans (hfee L)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Weight
end
