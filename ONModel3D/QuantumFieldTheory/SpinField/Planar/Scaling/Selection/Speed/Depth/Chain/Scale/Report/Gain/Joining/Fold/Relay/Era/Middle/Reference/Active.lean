module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Active

/-! Use the payment on the actual recent sum, retaining the same reader for any further prescribed marks. The side length and both magnetic coordinates are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 2600000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 1536

open Filter Meet Network Density.Graph
open Network.Flow (Frame Tuning Wide)
open Network.Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Lag.Puncture
open WordJet (Direction testNorm)
open Density.Graph.Exterior.Measured.Gram (localize)
open Selection.Reference (Expansion)
open Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Real (exp)
open scoped Topology Classical

variable {κ A X : Type} [Fintype κ] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {N : Tuning κ} {b : Book κ}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w J : ℕ → ℝ} {o : F.Tables} {α : Wide}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {g : Filter ℕ} {drift : Family ℕ X X} {d : ℕ → X}
    {k M M' s j : ℕ} {B C D G : ℝ}

open PowerSeries (coeff)
variable {t : F.Tone} {z : Site} {x : Point 2} {u v : ℤ} {ξ : X} {i : Fin 2}
    {P₃ P₄ P₅ M₆ d₀ m n : ℕ} {E₄ ε δ : ℝ} {V : ℕ → κ → ℕ → ℝ} {Y : Direction}

local notation "W₀" => window w s
local notation "y₀" => anchor t j z
local notation "q₀" => (y₀+x,F.tone v)
local notation "H₀" => Integral.Active w b t mark U o α R p s j ξ k M₆ P₄ ε (E₄*W₀) q₀
local notation "T₀" => ends z d₀ d₀ i
local notation "T₁" => extra F N j z d₀ i u v
local notation "Z₀" => Ratio.factor o α R p s n ξ (phase F u) N.apart

theorem Payment.reads (hpay : Payment w F N b mark U o α R p k M M' s j B C)
    (hw : 1 ≤ W₀) (hξ : ‖ξ‖ ≤ 1) (hM : M' ≤ M₆) (hE : C ≤ E₄)
    (hP : 2+2*Reconcile.Endpoint.length F ≤ P₄) (h₃ : 4+P₅ ≤ P₃)
    (hh : ∃ a : ℤ, F.ends.unit.val = F.period^a)
    (hr : ⌊(F.tone u).val/(Signal.step F j).val⌋₊ = d₀)
    (hm : 1 ≤ m) (hR : ∀ l < m, Region t y₀ x u v l (B*W₀))
    (hD : 0 ≤ D) (hv : ∀ l < m, ∀ c q, q ≤ k → |V (l+1) c q| ≤ D) (hn : k ≤ n)
    (hy : Integral.Reads b F q₀ m k P₃ (fun T => H₀ (T ∪ T₀)) V
      (pair y₀ (F.tone u) (F.tone u) i) Y δ) :
    ∀ T : Finset Signal.Mark, T.card ≤ P₅ → ∃ L, H₀ ((T ∪ T₁) ∪ T₀) L ∧
      ∀ q ≤ k, |coeff q Y - ((F.period^v)^3)⁻¹ * recent
        (fun l c h => coeff h (Z₀^2 * response b F N (localize L (y₀,F.tone u)) u v x i l c))
          V m q| ≤ δ + cost κ k m (F.period^v) (2*exp W₀) (exp (C*W₀)) D (w s^M) := by
  intro T hT
  have hcard : (T ∪ T₁).card ≤ P₃ := (Finset.card_union_le ..).trans
    ((Nat.add_le_add hT (extra_card ..)).trans ((Nat.add_comm ..).le.trans h₃))
  obtain ⟨L,hL,hY⟩ := hy _ hcard
  have hpin : T₁ ⊆ (T ∪ T₁) ∪ T₀ :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hfine : ends z d₀ (Ratio.distance F j (phase F u) N.apart) i ⊆ (T ∪ T₁) ∪ T₀ :=
    Finset.Subset.trans Finset.subset_union_left hpin
  have h₀ := hR 0 hm
  obtain ⟨hneq,hpaid⟩ := hpay.1 _ (phases F N hw h₀.first h₀.next).1 ξ hξ
  have ht (l : ℕ) (hl : l < m) := hpay.2 ξ hξ (x := x) (z := z) (u := u) (v := v)
    (E₄ := E₄) hL.applied hM hE hL.unit hP hL.pins hr hpin (hR l hl)
  exact ⟨L,hL,passage hL.pins hh h₀.left h₀.right hr Finset.subset_union_right hfine
    hneq (hpaid n hn) (Real.exp_pos _).le hD ht hv hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
