module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Marks are magnetic fields and entries of the stress tensor. The entry is
represented by its table at a small scale. In a fixed box all marks have
bounded prices, and they change little under a change of scale or position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

/-- A magnetic field or one entry of the stress tensor. -/
abbrev Mark := Fin 2 ⊕ (Fin 3 × Fin 3)

/-- The table of a mark at the scale `e`, centred at the origin. -/
def seed (Δ : ℝ) (W : Fin 3 → Fin 3 → Table) (e : ℝ) : Mark → Table
  | .inl l => MvPolynomial.X (l,0)
  | .inr j => scaled Δ e (W j.1 j.2)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {hν : IsFreeBoundaryState betaChi ν} {s : System Q Δ}
    {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)} {W : Fin 3 → Fin 3 → Table} {κ M δ ρ : ℝ}

/-- A small shift costs one constant. -/
theorem shifted_price (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}, Q ∈ clusterLaws ν F p → ∀ {Z : Table} {ρ A : ℝ} {v : Point 2},
      0 < ρ → ‖v‖ < ρ/2 → Z ∈ Clean (ball 0 (ρ/8)) → Priced hν F p Q Z (ρ/8) A → Priced hν F p Q (place v Z) ρ (C*A) := by
  obtain ⟨C,hC,h⟩ := Mobius.Table.product hν
  refine ⟨C,hC,fun {F p Q} hQ {Z ρ A v} hρ hv hZ hA => ?_⟩
  have h₁ := h hQ (n := 1) (fun _ => v) (fun _ => ρ/8) (fun _ => A) (fun _ => Z) hρ (fun _ => by positivity)
    (fun _ => hZ) (fun a b hab => absurd (Subsingleton.elim a b) hab) (fun _ => by linarith only [hv]) (fun _ => hA)
  simpa using h₁

theorem scaled_ball (h : Templates hν F p s T W κ M δ) (a b : Fin 3) {e : ℝ} (he : 0 < e) (he' : 2*e < ρ) :
    scaled Δ e (W a b) ∈ Clean (ball 0 ρ) := by
  have hu := unit_pos
  have hu₁ : unit < 1 := by unfold unit; norm_num
  refine clean_mono (inner_unit_ball ?_) (clean_scaled he (clean_mono (inner_mono (by linarith only [hu])) (h.clean a b)))
  have := mul_lt_mul_of_pos_left hu₁ he
  linarith only [this,he,he']

/-- The marks have a common price at small scales. -/
theorem seed_price (hS : IsRawField F) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν F p)
    (h : Templates hν F p s T W κ M δ) (hρ : 0 < ρ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ e, 0 < e → 2*e < ρ → ∀ μ : Mark,
      seed Δ W e μ ∈ Clean (ball 0 ρ) ∧ Priced hν F p Q (seed Δ W e μ) ρ A := by
  obtain ⟨A,hA,hl⟩ := leg_priced hν hS hp hQ hρ
  have hM := h.size.2.2.1
  refine ⟨A + M/ρ^(3:ℝ),by positivity,fun e he he' μ => ?_⟩
  cases μ with
  | inl l => exact ⟨clean_leg l (mem_ball_self hρ),(hl l).mono (le_add_of_nonneg_right (by positivity))⟩
  | inr j => exact ⟨scaled_ball h j.1 j.2 he he',(h.price j.1 j.2 e he ρ he').mono (le_add_of_nonneg_left hA)⟩

/-- Two small scales. -/
theorem seed_compare (h : Templates hν F p s T W κ M δ) (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p) (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ e₀ : ℝ in 𝓝[>] 0, ∀ e e', 0 < e → e ≤ e₀ → 0 < e' → e' ≤ e₀ → ∀ μ : Mark,
      Priced hν F p Q (seed Δ W e μ - seed Δ W e' μ) ρ η := by
  have hM := h.size.2.2.1
  have hδ := h.size.2.2.2
  have hlim : Tendsto (fun e : ℝ => M*e^δ/ρ^(3+δ)) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul M).div_const (ρ^(3+δ))
    rwa [Real.zero_rpow hδ.ne',mul_zero,zero_div] at h₁
  filter_upwards [hlim.eventually_le_const hη,Ioo_mem_nhdsGT (show 0 < ρ/2 by positivity)] with e₀ h₁ h₂ e e' he hee he' hee' μ
  have hone (a b : Fin 3) {e e' : ℝ} (he : e ≤ e₀) (he' : 0 < e') (h₃ : e' ≤ e) :
      Priced hν F p Q (scaled Δ e (W a b) - scaled Δ e' (W a b)) ρ η := by
    refine (h.compare a b e e' he' h₃ ρ (by linarith only [he,h₂.2])).mono (le_trans ?_ h₁)
    have h₄ := Real.rpow_le_rpow (he'.le.trans h₃) he hδ.le
    gcongr
  cases μ with
  | inl l =>
    have h₃ : seed Δ W e (.inl l) - seed Δ W e' (.inl l) = (0:ℝ) • (MvPolynomial.X (l,0) : Table) := by
      change (MvPolynomial.X (l,0) : Table) - MvPolynomial.X (l,0) = _
      rw [sub_self,zero_smul]
    obtain ⟨A,_,hl⟩ := leg_priced hν hS hp hQ hρ
    rw [h₃]
    exact ((hl l).smul 0).mono (by rw [abs_zero,zero_mul]; exact hη.le)
  | inr j =>
    rcases le_total e' e with h₃ | h₃
    · exact hone j.1 j.2 hee he' h₃
    · have h₄ := (hone j.1 j.2 hee' he h₃).smul (-1)
      rw [neg_one_smul,neg_sub,abs_neg,abs_one,one_mul] at h₄
      exact h₄

theorem priced_zero (hS : IsRawField F) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν F p) (hρ : 0 < ρ) :
    Priced hν F p Q 0 ρ 0 := by
  obtain ⟨A,_,hl⟩ := leg_priced hν hS hp hQ hρ
  have h := (hl 0).smul 0
  rwa [zero_smul,abs_zero,zero_mul] at h

/-- A small shift along one axis, uniformly in the scale. -/
theorem scaled_axis (h : Templates hν F p s T W κ M δ) (hQ : Q ∈ clusterLaws ν F p) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a b i : Fin 3) (e r : ℝ) (v : Point 2), 0 < e → e ≤ ρ/64 → 0 ≤ r → r ≤ κ*ρ/64 → ‖v‖ < ρ/4 →
      Priced hν F p Q (place (v + r • axis i) (scaled Δ e (W a b)) - place v (scaled Δ e (W a b))) ρ
        (B*((max e (r/κ))^δ + max e (r/κ))) := by
  obtain ⟨C,hC,hc⟩ := shifted_price hν
  obtain ⟨hκ,hκ₁,hM,hδ⟩ := h.size
  let B₁ := C*(M/(ρ/8)^(3+δ))
  let B₂ := C*(M/(ρ/8)^(4:ℝ))
  have hB₁ : 0 ≤ B₁ := by unfold B₁; positivity
  have hB₂ : 0 ≤ B₂ := by unfold B₂; positivity
  refine ⟨2*B₁+B₂,by positivity,fun a b i e r v he heρ hr hrρ hv => ?_⟩
  let f := max e (r/κ)
  have hf : 0 < f := he.trans_le (le_max_left _ _)
  have hfρ : f ≤ ρ/64 := max_le heρ ((div_le_iff₀ hκ).mpr (hrρ.trans (le_of_eq (by ring))))
  have hrκ : r ≤ κ*f := by
    have := (div_le_iff₀ hκ).mp (le_max_right e (r/κ))
    linarith only [this]
  let t := r/f
  have ht : t ∈ Set.Icc 0 κ := ⟨div_nonneg hr hf.le,(div_le_iff₀ hf).mpr hrκ⟩
  have htf : t*f = r := div_mul_cancel₀ r hf.ne'
  have hrρ' : r ≤ ρ/64 := hrκ.trans ((mul_le_of_le_one_left hf.le hκ₁).trans hfρ)
  have hnorm : ‖v + r • (axis i : Point 2)‖ < ρ/2 := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,axis,Pi.norm_single,norm_one,mul_one,Real.norm_of_nonneg hr]
    linarith only [hv,hrρ',hρ]
  let P := scaled Δ e (W a b)
  let P' := scaled Δ f (W a b)
  have hP : P ∈ Clean (ball 0 (ρ/8)) := scaled_ball h a b he (by linarith only [heρ,hρ])
  have hP' : P' ∈ Clean (ball 0 (ρ/8)) := scaled_ball h a b hf (by linarith only [hfρ,hρ])
  have hcomp : Priced hν F p Q (P' - P) (ρ/8) (M*f^δ/(ρ/8)^(3+δ)) :=
    h.compare a b f e he (le_max_left _ _) (ρ/8) (by linarith only [hfρ,hρ])
  have h₁ := hc hQ (v := v) hρ (by linarith only [hv,hρ]) (Submodule.sub_mem _ hP' hP) hcomp
  have h₂ := (hc hQ (v := v + r • axis i) hρ hnorm (Submodule.sub_mem _ hP' hP) hcomp).smul (-1)
  have hslide : slide i r P' ∈ Clean (ball 0 (ρ/8)) := by
    refine clean_mono ?_ (clean_place (r • axis i) (scaled_ball h a b hf (ρ := ρ/16) (by linarith only [hfρ,hρ])))
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,axis,Pi.norm_single,norm_one,mul_one,Real.norm_of_nonneg hr]
    linarith only [hx,hrρ',hρ]
  have hstep := h.slope a b i f hf t ht (ρ/8) (by linarith only [hfρ,hρ])
  rw [htf] at hstep
  have h₃ := hc hQ (v := v) hρ (by linarith only [hv,hρ]) (Submodule.sub_mem _ hslide hP') hstep
  have hsum := (h₁.add h₂).add h₃
  have hplace : place v (slide i r P') = place (v + r • axis i) P' := by
    rw [slide_place,place,place,place,push_push]
    have h₄ : ((fun x : Point 2 => x + v) ∘ fun x => x + r • axis i) = fun x => x + (v + r • axis i) := by
      funext x
      change x + r • axis i + v = x + (v + r • axis i)
      abel
    rw [h₄]
    simp only [mul_one]
  have htab : place v (P' - P) + (-1:ℝ) • place (v + r • axis i) (P' - P) + place v (slide i r P' - P') =
      place (v + r • axis i) P - place v P := by
    simp only [map_sub,hplace,neg_one_smul]
    abel
  rw [htab,abs_neg,abs_one,one_mul] at hsum
  refine hsum.mono ?_
  have h₅ : C*(M*f^δ/(ρ/8)^(3+δ)) = B₁*f^δ := by unfold B₁; ring
  have h₆ : C*(M*f/(ρ/8)^(4:ℝ)) = B₂*f := by unfold B₂; ring
  rw [h₅,h₆]
  have h₇ : 0 ≤ f^δ := Real.rpow_nonneg hf.le _
  change _ ≤ (2*B₁+B₂)*(f^δ + f)
  have h₈ := mul_nonneg hB₂ h₇
  have h₉ := mul_nonneg hB₁ hf.le
  linarith only [h₈,h₉]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
