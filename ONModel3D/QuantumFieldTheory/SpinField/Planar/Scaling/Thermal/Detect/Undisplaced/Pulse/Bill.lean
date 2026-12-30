module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Overlap.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input

/-! The cost of the masks is small when the removed neighborhoods are small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Cost

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse
open Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

section

variable {β : ℝ}

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open Displacement.Report.Layer (rect)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {η c d M ε : ℝ}

/-- One majorant of the pair moments in blocks of one radius. -/
def Envelope (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (M γ C : ℝ) (B : ℕ) : Prop :=
  ∀ (hb : 0 ≤ β) (y : Site) (Λ : Finset Site),
    move y (box (20*B)) ⊆ Λ → ∀ R : Finset (Site × Site), R.card ≤ 343 →
    ∃ f : Site → Site → ℝ, (∀ x z, 0 ≤ f x z) ∧
      (∑ x ∈ move y (box (7*B)), ∑ z ∈ move y (box (7*B)), f x z ^ γ) ≤
        C*(B:ℝ)^6 ∧
      Covers hb Λ (R.biUnion rect) (move y (box (7*B))) B M (boxSum μ B) f

theorem envelope (ht : Current.BoundedTwist) (hη : 0 < η) (hc : 0 < c)
    (hg : Scaling.Thermal.Reheat.Growth η c d) (hm : 0 < M) :
    ∃ γ C : ℝ, 1 < γ ∧ ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)), Row β μ →
      ∀ B : ℕ, 1 ≤ B → (B:ℝ) * Thermal.m β ≤ 1 → Envelope β μ M γ C B := by
  obtain ⟨γ,C,hγ,_,h⟩ := Detect.Window.Bridge.Overlap.uniform ht hη hc hg (show 0 < 4*M by positivity)
  refine ⟨γ,C,hγ,?_⟩
  intro β μ hμ B hB hmass hb y Λ hΛ R hR
  obtain ⟨f,hf,hs,hp⟩ := h β μ hμ hB hmass y Λ hΛ R hR
  refine ⟨f,hf,hs,?_⟩
  intro I _ A hA hl a z ha hz i j
  exact hp A hA hl i j a z ha hz

/-- The number of allowed pairs is chosen before the temperature. -/
theorem uniform {γ C : ℝ} (hγ : 1 < γ) (hm : 0 < M) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)), Row β μ →
      ∀ {B : ℕ}, Envelope β μ M γ C B → 1 ≤ B → ∀ (y : Site) (Λ S : Finset Site),
      move y (box (20*B)) ⊆ Λ → (∃ R : Finset (Site × Site), R.card ≤ 343 ∧ S = R.biUnion rect) →
      ∀ (σ₀ : SpinConfiguration 2) {K : Type} [Fintype K] (x : K → Site)
        (b : K → ℝ) (m : K → K → Bool) (H : Finset (Site × Site)),
      (∀ k, x k ∈ move y (box (7*B))) → Twice x → (∀ k, 0 ≤ b k) →
      (∀ k, b k ^ 2 ≤ M / boxSum μ B) → (H.card : ℝ) ≤ δ * (B:ℝ)^6 →
      (∀ k l, x k ∉ S → m k l = true → (x k,x l) ∈ H) →
      bill (volumeLaw β Λ 0 σ₀) S x b m ≤ ε := by
  obtain ⟨δ,hδ,hu⟩ := sparse (I := Site) (C := C) hγ (show 0 < ε / (16 * M^2) by positivity)
  refine ⟨δ,hδ,?_⟩
  rintro β μ hμ B henv hB y Λ S hΛ ⟨R,hR,rfl⟩ σ₀ K _ x b m H hx hn hb hq hh hH
  obtain ⟨f,hf,hs,hcov⟩ := henv hμ.pos.le y Λ hΛ R hR
  have hsub (k) : x k ∈ Λ :=
    hΛ (in_cube.mpr ((in_cube.mp (hx k)).trans (Nat.cast_le.mpr (by omega))))
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  refine (bill_le hμ.pos.le Λ _ σ₀ (x := fun k => ⟨x k,hsub k⟩) hcov hf hm.le (hμ.boxSum_pos B) hB
    hx hn hb hq m hH).trans ?_
  refine (mul_le_mul_of_nonneg_left (hu (by positivity) hf hs hh) (by positivity :
    0 ≤ 16 * M ^ 2 / (B:ℝ)^6)).trans_eq ?_
  field_simp

/-- A row may remove an arbitrary subtable around itself. Rows near pins
may remove the entire table. The mask can vary from one row to the next. -/
theorem local_bill {γ C : ℝ} (hγ : 1 < γ) (hm : 0 < M) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ B : ℕ in atTop, ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)),
      Row β μ → Envelope β μ M γ C B → ∀ (y : Site) (Λ S : Finset Site),
      move y (box (20*B)) ⊆ Λ → (∃ R : Finset (Site × Site), R.card ≤ 343 ∧ S = R.biUnion Displacement.Report.Layer.rect) →
      ∀ (σ₀ : SpinConfiguration 2) {K : Type} [Fintype K] (x : K → Site)
        (b : K → ℝ) (m : K → K → Bool),
      (∀ k, x k ∈ move y (box (7*B))) → Twice x → (∀ k, 0 ≤ b k) →
      (∀ k, b k ^ 2 ≤ M / NonGaussian.boxSum μ B) →
      (∀ k l, x k ∉ S → m k l = true → Near S (u * B) (x k) (x l)) →
      bill (volumeLaw β Λ 0 σ₀) S x b m ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := uniform (C := C) hγ hm he
  obtain ⟨u,hu',hh'⟩ := near_pairs hδ
  refine ⟨u,hu',?_⟩
  filter_upwards [eventually_ge_atTop 1, hh'] with B hB hpair
  rintro β μ hμ henv y Λ S hΛ ⟨R,hR,rfl⟩ σ₀ K _ x b m hx hn hb hq hd
  obtain ⟨H,hH,hh⟩ := hpair y R hR
  exact h β μ hμ henv hB y Λ _ hΛ ⟨R,hR,rfl⟩ σ₀ x b m H hx hn hb hq hH
    (fun k l hks hm' => hh _ (hx k) _ (hx l) hks (hd k l hks hm'))

end

section

variable {β : ℝ}

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open NonGaussian (betaChi boxSum)
open Block (width center)

variable {μ : Grid.Law} {M ε : ℝ}

theorem block_bill {γ C : ℝ} (hγ : 1 < γ) (hm : 0 < M) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ L : ℕ in atTop, ∀ (β : ℝ) (μ : Grid.Law), Row β μ →
      Envelope β μ M γ C (Block.width L) → ∀ (c v : Site) (J : Finset Site),
      J ∈ Block.pinsets v → ∀ {K : Type} [Fintype K] (x : K → Site)
        (b : K → ℝ) (m : K → K → Bool),
      (∀ k, x k ∈ move (Block.center c L v) (box (7 * Block.width L))) →
      Twice x → (∀ k, 0 ≤ b k) → (∀ k, b k ^ 2 ≤ M / NonGaussian.boxSum μ (Block.width L)) →
      (∀ k l, x k ∉ Block.region c L J → m k l = true →
        Near (Block.region c L J) (u * Block.width L) (x k) (x l)) →
      bill (Block.law β (Block.center c L v) (5 * Block.width L)) (Block.region c L J) x b m ≤ ε := by
  obtain ⟨u,hu',hh⟩ := local_bill (C := C) hγ hm he
  refine ⟨u,hu',?_⟩
  have ht : Tendsto Block.width atTop atTop :=
    tendsto_atTop_mono (f := fun L : ℕ => L) (fun L => by unfold Block.width; omega) tendsto_id
  filter_upwards [ht.eventually hh] with L hL
  intro β μ hμ henv c v J hJ K _ x b m hx hn hb hq hd
  let y := Block.center c L v
  have hv : move y (box (20 * Block.width L)) ⊆ move y (box (4 * (5 * Block.width L))) := by
    rw [← mul_assoc]
    exact Finset.Subset.refl _
  exact hL β μ hμ henv y _ _ hv (Block.pinsets_rect c L hJ) (exterior 0) x b m hx hn hb hq hd

end

section

variable {β : ℝ}

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open NonGaussian (betaChi boxSum)
open Block (width center)
open Height.Distance (Profile)

variable {ν : Grid.Law} {M ε : ℝ}

variable (β) in
/-- The two subpanels need only be disjoint subsets of the chosen labels. -/
def RowBound (ν : Grid.Law) (M ε u : ℝ) (L : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] {N : Nets} {r : ℕ} {ω : Nets.Sample} {b : Bool}
    {j : I → Nets.Label} {A B D : Finset I} {c v : Site} {J : Finset Site},
    Block.Panel N r ω b j D c L v → J ∈ Block.pinsets v → A ⊆ D → B ⊆ D → Disjoint A B →
    Fine N (u * Block.width L) → ∀ z : Height.Distance.Profile,
    (∀ i ∈ D, Block.precision N ν ω b z (j i) ≤ M / NonGaussian.boxSum ν (Block.width L)) →
    bill (Block.law β (Block.center c L v) (5 * Block.width L)) (Block.region c L J)
      (Cost.position N r ω j A B) (Cost.amplitude N r ω j A B ν b z)
      (mask N r ω j A B (Block.region c L J) (u * Block.width L)) ≤ ε

theorem row_bill {γ C : ℝ} (hγ : 1 < γ) (hm : 0 < M) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ∀ᶠ L : ℕ in atTop,
      4 ≤ u * (Block.width L : ℝ) ∧ ∀ (β : ℝ) (ν : Grid.Law), Row β ν →
        Envelope β ν M γ C (Block.width L) → RowBound β ν M ε u L := by
  obtain ⟨u,hu',hh⟩ := block_bill (C := C) hγ hm he
  let t := min 1 u
  have ht : 0 < t := lt_min one_pos hu'
  have ht' : Tendsto (fun L => t * (Block.width L : ℝ)) atTop atTop := by
    refine Tendsto.const_mul_atTop ht (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (f := fun L : ℕ => L) (fun L => by unfold Block.width; omega) tendsto_id
  refine ⟨t,ht,min_le_left ..,?_⟩
  filter_upwards [hh, ht'.eventually (eventually_ge_atTop 4)] with L hL hd
  refine ⟨hd,?_⟩
  intro β ν hν henv I _ N r ω b j A B D c v J hp hJ ha hb hd' hf z hq
  have hx := position_inside hp ha hb
  refine hL β ν hν henv c v J hJ _ _ _ hx (twice ha hb hd' hp.distinct)
    (amplitude_nonneg N r ω j A B ν b z) ?_ ?_
  · intro k
    rw [amplitude_eq]
    have hv := hq _ (label_mem ha hb k)
    by_cases h : 0 ≤ Block.precision N ν ω b z (j (Cost.label N r ω j A B k))
    · rw [Real.sq_sqrt h]
      exact hv
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg hm.le (hν.boxSum_pos _).le
  intro k l _ h
  have htu : t * (Block.width L : ℝ) ≤ u * Block.width L := mul_le_mul_of_nonneg_right
    (min_le_right ..) (by positivity)
  rcases mask_near (S := Block.region c L J) hf (by linarith only [hd]) k l h with ⟨x,hx',he'⟩ | he'
  · exact .inl ⟨x,hx',he'.trans (by linarith only [htu])⟩
  exact .inr (he'.trans (by linarith only [htu]))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Cost
end
