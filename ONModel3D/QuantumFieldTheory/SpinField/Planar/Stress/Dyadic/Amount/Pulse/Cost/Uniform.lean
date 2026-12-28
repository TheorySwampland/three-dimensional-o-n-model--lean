module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Regular

/-! Small total innovation for an arbitrary pattern of exceptional pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open Scaling.Thermal.Reheat (Growth)
open Displacement.Report.Layer (rect)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {η c d M ε : ℝ}

def Envelope (μ : ProbabilityMeasure (SpinConfiguration 2)) (M : ℝ) : Prop :=
  ∃ γ C : ℝ, 1 < γ ∧ ∀ {B : ℕ}, 1 ≤ B → ∀ (y : Site) (Λ : Finset Site),
    move y (box (20*B)) ⊆ Λ → ∀ R : Finset (Site × Site), R.card ≤ 343 →
    ∃ f : Site → Site → ℝ, (∀ x z, 0 ≤ f x z) ∧
      (∑ x ∈ move y (box (7*B)), ∑ z ∈ move y (box (7*B)), f x z ^ γ) ≤
        C*(B:ℝ)^6 ∧
      Covers betaChi_pos.le Λ (R.biUnion rect) (move y (box (7*B))) B M (boxSum μ B) f

theorem envelope_growth (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hc : 0 < c) (hg : Growth η c d) (hm : 0 < M) :
    Envelope μ M := by
  obtain ⟨γ,C,hγ,_,h⟩ := Overlap.uniform hμ ht hη hc hg (show 0 < 4*M by positivity)
  refine ⟨γ,C,hγ,?_⟩
  intro B hB y Λ hΛ R hR
  obtain ⟨f,hf,hs,hp⟩ := h hB y Λ hΛ R hR
  refine ⟨f,hf,hs,?_⟩
  intro I _ A hA hl a z ha hz i j
  exact hp A hA hl i j a z ha hz

theorem envelope_regular {L : ℝ} (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ R, NonGaussian.Charge.Regular (boxSum μ) (3/2 + η) L R) (hm : 0 < M) :
    Envelope μ M := by
  obtain ⟨γ,C,hγ,_,h⟩ := Overlap.uniform_regular hμ ht hη hL hg (show 0 < 4*M by positivity)
  refine ⟨γ,C,hγ,?_⟩
  intro B hB y Λ hΛ R hR
  obtain ⟨f,hf,hs,hp⟩ := h hB y Λ hΛ R hR
  refine ⟨f,hf,hs,?_⟩
  intro I _ A hA hl a z ha hz i j
  exact hp A hA hl i j a z ha hz

theorem uniform (hμ : IsFreeBoundaryState betaChi μ) (hu : Envelope μ M)
    (hm : 0 < M) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {B : ℕ}, 1 ≤ B → ∀ (y : Site) (Λ S : Finset Site),
      move y (box (20*B)) ⊆ Λ → (∃ R : Finset (Site × Site), R.card ≤ 343 ∧ S = R.biUnion rect) →
      ∀ (σ₀ : SpinConfiguration 2) {K : Type} [Fintype K] (x : K → Site)
        (b : K → ℝ) (m : K → K → Bool) (H : Finset (Site × Site)),
      (∀ k, x k ∈ move y (box (7*B))) → Twice x → (∀ k, 0 ≤ b k) →
      (∀ k, b k ^ 2 ≤ M / boxSum μ B) → (H.card : ℝ) ≤ δ * (B:ℝ)^6 →
      (∀ k l, x k ∉ S → m k l = true → (x k,x l) ∈ H) →
      bill (volumeLaw betaChi Λ 0 σ₀) S x b m ≤ ε := by
  obtain ⟨γ,C,hγ,h⟩ := hu
  obtain ⟨δ,hδ,hu⟩ := sparse_bill betaChi_pos.le (C := C) hγ hm he
  refine ⟨δ,hδ,?_⟩
  rintro B hB y Λ S hΛ ⟨R,hR,rfl⟩ σ₀ K _ x b m H hx hn hb hq hh hH
  obtain ⟨f,hf,hs,hcov⟩ := h hB y Λ hΛ R hR
  have hsub (k) : x k ∈ Λ :=
    hΛ (in_cube.mpr ((in_cube.mp (hx k)).trans (Nat.cast_le.mpr (by omega))))
  exact hu σ₀ hcov hf hs (boxSum_pos hμ B) hB (fun k => ⟨x k,hsub k⟩) b m H hx hn hb hq hh hH

/-- A row may remove an arbitrary subtable around itself. Rows near pins
may remove the entire table. The mask can vary from one row to the next. -/
theorem local_bill (hμ : IsFreeBoundaryState betaChi μ) (hu : Envelope μ M)
    (hm : 0 < M) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ B : ℕ in atTop, ∀ (y : Site) (Λ S : Finset Site),
      move y (box (20*B)) ⊆ Λ → (∃ R : Finset (Site × Site), R.card ≤ 343 ∧ S = R.biUnion rect) →
      ∀ (σ₀ : SpinConfiguration 2) {K : Type} [Fintype K] (x : K → Site)
        (b : K → ℝ) (m : K → K → Bool),
      (∀ k, x k ∈ move y (box (7*B))) → Twice x → (∀ k, 0 ≤ b k) →
      (∀ k, b k ^ 2 ≤ M / boxSum μ B) →
      (∀ k l, x k ∉ S → m k l = true → Near S (u * B) (x k) (x l)) →
      bill (volumeLaw betaChi Λ 0 σ₀) S x b m ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := uniform hμ hu hm he
  obtain ⟨u,hu',hh'⟩ := near_pairs hδ
  refine ⟨u,hu',?_⟩
  filter_upwards [eventually_ge_atTop 1, hh'] with B hB hpair
  rintro y Λ S hΛ ⟨R,hR,rfl⟩ σ₀ K _ x b m hx hn hb hq hd
  obtain ⟨H,hH,hh⟩ := hpair y R hR
  exact h hB y Λ _ hΛ ⟨R,hR,rfl⟩ σ₀ x b m H hx hn hb hq hH
    (fun k l hks hm' => hh _ (hx k) _ (hx l) hks (hd k l hks hm'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
