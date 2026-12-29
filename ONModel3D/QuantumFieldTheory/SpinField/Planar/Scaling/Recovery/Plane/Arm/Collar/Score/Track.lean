module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Score.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Prediction.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Patch
import Mathlib.Tactic.Linarith

/-! Choose each digit depth on the true law before either of the
auxiliary cutoffs. On the common realization these digit indicators
inherit the magnetic limit of the full-angle labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Filter Finset MeasureTheory StatisticalMechanics
open Scaling.Equator.Contact.Outer
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Separation.Transfer (Square)
open Recovery.Relay.Label (decode clip clip_nonneg clip_le_one measurable_clip)
open Redraw (flag)
open Entry.Reveal (seen)
open NonGaussian (betaChi)
open scoped Topology

theorem seen_face (B : Set UniqueCFT.Entropy.Sweep.Site) : seen B ≤ Recovery.Plane.face :=
  CenterPlane.observed_mono (fun _ hx => by
    obtain ⟨x,_,rfl⟩ := hx
    rfl)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {μ : FieldLaw 2}

theorem plane_limit {F : ℕ → Config → ℝ} {g : Field 2 → ℝ}
    (hG : MeasurePreserving G ρ μ.toMeasure)
    (hP : Transports ρ ν.toMeasure μ π G (fun _ => Recovery.Plane.face) zeroRecord)
    (hfm : ∀ i, Measurable[Recovery.Plane.face] (F i))
    (hf : ∀ i σ, 0 ≤ F i σ ∧ F i σ ≤ 1)
    (hg : Measurable g) (hg' : ∀ φ, 0 ≤ g φ ∧ g φ ≤ 1)
    (hs : Square ρ (fun i => F i ∘ π i) (g ∘ G)) :
    ∃ g₀ : Field 2 → ℝ, Measurable[zeroRecord] g₀ ∧ (∀ φ, |g₀ φ| ≤ 1) ∧
      Square ρ (fun i => F i ∘ π i) (g₀ ∘ G) := by
  have hF (i : ℕ) := Multiply.mem_unit (ν := ν.toMeasure) ((hfm i).mono Recovery.Plane.face_le le_rfl) (hf i)
  have hS := hP.project (Multiply.mem_unit (ν := μ.toMeasure) hg hg') hF hs
  have hEq (i : ℕ) : ν.toMeasure[F i | Recovery.Plane.face] = F i :=
    condExp_of_stronglyMeasurable Recovery.Plane.face_le (hfm i).stronglyMeasurable
      ((hF i).integrable one_le_two)
  simp_rw [hEq] at hS
  let g₁ := μ.toMeasure[g | zeroRecord]
  let g₀ := clip ∘ g₁
  have h₁ : Measurable[zeroRecord] g₁ := stronglyMeasurable_condExp.measurable
  have h₀ : Measurable[zeroRecord] g₀ := measurable_clip.comp h₁
  have hb : ∀ φ, |g₀ φ| ≤ 1 := fun φ => (abs_of_nonneg (clip_nonneg (g₁ φ))).trans_le (clip_le_one _)
  have ht := Multiply.square_clip_limit hS ((h₁.mono hP.limit le_rfl).comp hG.measurable)
    (fun i ξ => hf i (π i ξ))
  exact ⟨g₀,h₀,hb,ht⟩

variable {A B : ℕ → Finset UniqueCFT.Entropy.Sweep.Site} {K : Type} [Fintype K] [DecidableEq K]
    {N : ℕ} {u : ℕ → Config → K → Fin (N+1)} {b : ℕ → Config → K} {η : ℝ}

omit [IsProbabilityMeasure ρ] in
theorem choose_digits (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure)
    (hAB : ∀ i, A i ⊆ B i)
    (hm : ∀ i j, MeasurableSet[seen (B i)] (u i ⁻¹' {j})) (hη : 0 < η)
    (hs : ∀ᶠ i in atTop, (∑ j, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure
      (seen (B i)) (b i) j x - decode N (u i x j)| ∂ν.toMeasure) ≤ η) :
    ∃ (k : ℕ → ℕ) (f : ∀ i, Entry.Head (A i) (B i) (k i) → K → Fin (N+1)),
      (∀ j, Tendsto (fun i => ∫ ξ,
        ((indicator (hAB i) (f i) j).value (π i ξ) - flag j (u i (π i ξ)))^2 ∂ρ)
        atTop (𝓝 0)) ∧
      ∀ᶠ i in atTop, (∑ j, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure
        (seen (B i)) (b i) j x - decode N (f i (Entry.head (A i) (B i) (k i) x) j)|
        ∂ν.toMeasure) ≤ η + η := by
  let I := K → Fin (N+1)
  choose f hf using fun i => Entry.approx_split (ν := ν.toMeasure) (hAB i) (hm i)
  have hF (i : ℕ) : Entry.Face ν.toMeasure (A i) (B i) (u i) (f i) := hf i
  have hM (i : ℕ) : Measurable (u i) :=
    measurable_to_countable' fun j => Entry.Reveal.seen_le _ _ (hm i j)
  let error (i m : ℕ) (j : I) :=
    ∫ x, (flag j (f i m (Entry.head (A i) (B i) m x)) - flag j (u i x))^2 ∂ν.toMeasure
  let budget (i : ℕ) (g : Config → I) :=
    ∑ j, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure (seen (B i)) (b i) j x -
      decode N (g x j)| ∂ν.toMeasure
  have hchoose (i : ℕ) : ∃ m : ℕ, (∀ j, error i m j ≤ 1/((i:ℝ)+1)) ∧
      (budget i (u i) ≤ η → budget i (f i m ∘ Entry.head (A i) (B i) m) ≤ η + η) := by
    have e₁ : ∀ᶠ m : ℕ in atTop, ∀ j : I, error i m j ≤ 1/((i:ℝ)+1) :=
      eventually_all.mpr fun j => ((hF i j).limit.eventually_lt_const (by positivity)).mono
        fun _ hm => hm.le
    have e₂ : ∀ᶠ m : ℕ in atTop,
        budget i (u i) ≤ η → budget i (f i m ∘ Entry.head (A i) (B i) m) ≤ η + η := by
      by_cases h : budget i (u i) ≤ η
      · exact (Entry.eventually_score (b i) (hM i) (hF i) hη h).mono fun _ hm _ => hm
      · exact .of_forall fun _ hi => (h hi).elim
    exact (e₁.and e₂).exists
  choose k hk using hchoose
  refine ⟨k,fun i => f i (k i),fun j => ?_,hs.mono fun i hi => (hk i).2 hi⟩
  have htrack : Tendsto (fun i => error i (k i) j) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => (hk i).1 j) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine htrack.congr fun i => ?_
  let g (x : Config) := (flag j (f i (k i) (Entry.head (A i) (B i) (k i) x)) - flag j (u i x))^2
  have hgm : Measurable g :=
    (((measurable_of_countable (flag j ∘ f i (k i))).comp (Entry.measurable_head _ _ _)).sub
      ((measurable_of_countable (flag j)).comp (hM i))).pow_const 2
  change (∫ x, g x ∂ν.toMeasure) = _
  simp_rw [indicator_value]
  rw [← (hπ i).map_eq, integral_map (hπ i).measurable.aemeasurable hgm.aestronglyMeasurable]

theorem combine_limits {F H : ℕ → Ξ → ℝ} {g : Ξ → ℝ}
    (hm : ∀ i, Measurable (F i)) (hb : ∀ i x, 0 ≤ F i x ∧ F i x ≤ 1)
    (hH : Square ρ H g)
    (hFH : Tendsto (fun i => ∫ x, (F i x - H i x)^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, (F i x - g x)^2 ∂ρ) atTop (𝓝 0) := by
  have hF (i : ℕ) := Multiply.mem_unit (ν := ρ) (hm i) (hb i)
  have htop := (hFH.add hH.limit).const_mul (2 : ℝ)
  simp only [add_zero,mul_zero] at htop
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) htop
  have h₁ := ((hF i).sub (hH.varying i)).integrable_sq
  have h₂ := ((hH.varying i).sub hH.fixed).integrable_sq
  simp only [Pi.sub_apply] at h₁ h₂
  rw [← integral_add h₁ h₂, ← integral_const_mul]
  refine integral_mono ((hF i).sub hH.fixed).integrable_sq ((h₁.add h₂).const_mul _) fun x => ?_
  nlinarith [sq_nonneg ((F i x - H i x) - (H i x - g x))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
