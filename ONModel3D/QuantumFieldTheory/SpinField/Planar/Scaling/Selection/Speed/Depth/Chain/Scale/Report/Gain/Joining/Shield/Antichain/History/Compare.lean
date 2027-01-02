module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Budget

/-! Spend the attached histories at their first stops. Either the same bound on the second reading or a direct residual estimate resolves the observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

open Precision (Layer remaining schedule)
open Physical.Stationary.Measured (Resolved)
open Initial (cap)
open Real (exp)
variable {D h w : ℕ} {y r B b a χ C δ x z z₀ : ℝ}

open Turn
open Turn.Draw (Marked)
open Precision.Partition (Objects Region payment)
open Translation.Packet (capacity packets)
variable {E : ℕ → Objects} {cost : ℕ → Finset Site → ℝ} {H : ℝ}
    {P : ℕ → Register Site → ℝ → ℝ → Prop}
    {R : Register Site} {v : ℕ → ℝ}
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log)
open Translation.Packet (allowance)
variable {q K : ℝ} {M : ℕ} {G : ℕ → Finset Site → ℝ → ℝ → Prop}

theorem Carried.compare (h₀ : Carried A H E (envelope m M q K) h B G)
    (hc : Cluster L ℓ N A l) (hn : (names L ℓ l A).card ≤ n)
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hB : 0 ≤ B)
    (hs : ∀ j < h, ∀ X ∈ E j, Precision.Count.Connected H X)
    (hq : 0 < q) (ha : Precision.Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hK : 0 ≤ K) (hb : 2 ≤ (width m:ℝ)) (hM : 0 < M)
    (h₁ : G 0 ∅ x z₀) (hy : 1 ≤ y) (hr : 0 ≤ r) (ht : y*r ≤ 1)
    (hp : B ≤ 4*(cap b r n * a^χ)) (hf : 2*w*(Translation.Packet.allowance m H*K) ≤ r)
    (he : y*|z₀-z| ≤ B ∨ ∃ G', Carried A H E (envelope m M q K) h B G' ∧ G' 0 ∅ z z₀) :
    Resolved x z b r n a χ y D := by
  have hA : 0 ≤ Translation.Packet.allowance m H :=
    mul_nonneg (Nat.cast_nonneg _) (Precision.Count.fee_pos H 2).le
  have hl := h₀.transfers.first hH hw hB hs hq ha hK hb hM (traced_initial h₁)
  refine parent_margin hc hn hy hr ht hB hp (mul_nonneg hA hK) zero_le_one
    (by rw [mul_one]; exact hf) hl ?_
  rcases he with he|⟨G',hG,h₀'⟩
  · exact Or.inl he
  exact Or.inr (hG.transfers.first hH hw hB hs hq ha hK hb hM (traced_initial h₀'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
