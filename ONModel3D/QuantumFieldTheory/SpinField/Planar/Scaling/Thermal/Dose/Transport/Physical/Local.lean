module

public import UniqueCFT.Conformal.Domain.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Tensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Heat applied to the vacuum orbit of a bounded local algebra is compact.
The joint vacuum with a spacelike translate is approximated by finitely
many product vectors, and three positive translations carry this estimate
to imaginary time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Diamond.Domain
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
open Splitting
open Filter Set UniformSpace Complex
open scoped Topology InnerProductSpace TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Small matrix elements on a finite set of vectors. -/
def Small (s : Finset E) (δ : ℝ) (X : E →L[ℂ] E) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ‖⟪X u, v⟫_ℂ‖ ≤ δ

theorem Small.mono {s t : Finset E} {δ ε : ℝ} {X : E →L[ℂ] E} (h : Small t δ X) (hs : s ⊆ t)
    (hd : δ ≤ ε) : Small s ε X := fun u hu v hv => (h u (hs hu) v (hs hv)).trans hd

private theorem pure_small (z w : E ⊗[ℂ] E) (C : ℝ) :
    ∀ η > (0:ℝ), ∃ (s : Finset E) (δ : ℝ), 0 < δ ∧ ∀ X Y : E →L[ℂ] E, ‖Y‖ ≤ C → Small s δ X →
      ‖⟪rep X 1 (z : Product E), rep 1 Y (w : Product E)⟫_ℂ‖ ≤ η := by
  classical
  have add (f : E ⊗[ℂ] E → E ⊗[ℂ] E → Prop)
      (hf : ∀ a b, f a b ↔ ∀ η > (0:ℝ), ∃ (s : Finset E) (δ : ℝ), 0 < δ ∧ ∀ X Y : E →L[ℂ] E,
        ‖Y‖ ≤ C → Small s δ X → ‖⟪rep X 1 (a : Product E), rep 1 Y (b : Product E)⟫_ℂ‖ ≤ η) :
      (∀ a b c, f a c → f b c → f (a + b) c) ∧ ∀ a b c, f a b → f a c → f a (b + c) := by
    constructor <;> intro a b c h k <;> rw [hf] at h k ⊢ <;> intro η hη <;>
      obtain ⟨s, δ, hδ, h⟩ := h (η / 2) (half_pos hη) <;>
      obtain ⟨t, ε, hε, k⟩ := k (η / 2) (half_pos hη) <;>
      refine ⟨s ∪ t, min δ ε, lt_min hδ hε, fun X Y hY hX => ?_⟩ <;>
      have h₁ := h X Y hY (hX.mono Finset.subset_union_left (min_le_left _ _)) <;>
      have h₂ := k X Y hY (hX.mono Finset.subset_union_right (min_le_right _ _)) <;>
      rw [Completion.coe_add, map_add]
    · rw [inner_add_left]
      exact (norm_add_le _ _).trans (by linarith)
    · rw [inner_add_right]
      exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨hl, hr⟩ := add _ fun _ _ => Iff.rfl
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => exact hl a b w ha hb
  | tmul a b =>
    induction w using TensorProduct.inductionOn with
    | add c d hc hd => exact hr _ c d hc hd
    | tmul c d =>
      intro η hη
      refine ⟨{a, c}, η / (‖b‖ * (|C| * ‖d‖) + 1), by positivity, fun X Y hY hX => ?_⟩
      change ‖⟪rep X 1 (pair a b), rep 1 Y (pair c d)⟫_ℂ‖ ≤ η
      rw [rep_pair, rep_pair, inner_pair, norm_mul]
      have h₁ := hX a (by simp) c (by simp)
      have h₂ : ‖⟪b, Y d⟫_ℂ‖ ≤ ‖b‖ * (|C| * ‖d‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((Y.le_opNorm d).trans (mul_le_mul_of_nonneg_right (hY.trans (le_abs_self C))
            (norm_nonneg _))) (norm_nonneg _))
      refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le

/-- A bounded product pairing is small on operators whose finitely many
matrix elements are small. -/
theorem product_small (w : Product E) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (s : Finset E) (δ : ℝ), 0 < δ ∧ ∀ X Y : E →L[ℂ] E, ‖X‖ ≤ C → ‖Y‖ ≤ C → Small s δ X →
      ‖⟪rep X 1 w, rep 1 Y w⟫_ℂ‖ ≤ η := by
  let D := |C| ^ 2 * (‖w‖ + (‖w‖ + 1)) + 1
  have hD : 0 < D := by positivity
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (Metric.mem_closure_iff.mp
    (Completion.denseRange_coe (α := E ⊗[ℂ] E) w)) (min 1 (η / (2 * D)))
      (lt_min one_pos (by positivity))
  rw [dist_eq_norm] at hz
  have h₁ : ‖w - z‖ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have h₂ : ‖w - z‖ ≤ η / (2 * D) := (hz.trans_le (min_le_right _ _)).le
  have h₃ : ‖(z : Product E)‖ ≤ ‖w‖ + 1 := by
    have := norm_sub_norm_le (z : Product E) w
    rw [norm_sub_rev] at this
    linarith
  obtain ⟨s, δ, hδ, h⟩ := pure_small z z C (η / 2) (half_pos hη)
  refine ⟨s, δ, hδ, fun X Y hX hY hs => ?_⟩
  have hx (v : Product E) : ‖rep X 1 v‖ ≤ |C| * ‖v‖ := by
    refine ((rep X 1).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (Borchers.rep_norm_le X 1).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le).trans (hX.trans (le_abs_self C)))
  have hy (v : Product E) : ‖rep 1 Y v‖ ≤ |C| * ‖v‖ := by
    refine ((rep 1 Y).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (Borchers.rep_norm_le 1 Y).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ContinuousLinearMap.norm_id_le).trans (hY.trans (le_abs_self C)))
  have he : ⟪rep X 1 w, rep 1 Y w⟫_ℂ = ⟪rep X 1 (w - z), rep 1 Y w⟫_ℂ +
      (⟪rep X 1 (z : Product E), rep 1 Y (w - z)⟫_ℂ +
        ⟪rep X 1 (z : Product E), rep 1 Y (z : Product E)⟫_ℂ) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  have b₁ : ‖⟪rep X 1 (w - z), rep 1 Y w⟫_ℂ‖ ≤ |C| ^ 2 * ‖w‖ * ‖w - z‖ :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul (hx _) (hy _) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have b₂ : ‖⟪rep X 1 (z : Product E), rep 1 Y (w - z)⟫_ℂ‖ ≤ |C| ^ 2 * (‖w‖ + 1) * ‖w - z‖ :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul (hx _) (hy _) (norm_nonneg _)
      (by positivity)).trans (by
        have := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ |C| ^ 2 * ‖w - z‖)
        linarith))
  have b₃ := h X Y hY hs
  have b₄ : |C| ^ 2 * (‖w‖ + (‖w‖ + 1)) * ‖w - z‖ ≤ η / 2 := by
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) h₂ (norm_nonneg _) hD.le).trans_eq ?_
    change D * (η / (2 * D)) = η / 2
    field_simp
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  linarith

variable [CompleteSpace E] {U : OneParameterUnitaryGroup E} {S : Heat U} {A B : VonNeumannAlgebra E}
    {Ω : E}

/-- On a box of real translations the algebra is carried into another
algebra, with the same bound on every operator. -/
def Carries (G : Tube S 1) (Ω : E) (A B : VonNeumannAlgebra E) (d R : ℝ) : Prop :=
  ∃ I J K : Interval d R, ∀ a ∈ Ioo I.left I.right, ∀ b ∈ Ioo J.left J.right,
    ∀ c ∈ Ioo K.left K.right, ∀ X ∈ A, ∃ Y ∈ B, ‖Y‖ ≤ ‖X‖ ∧
      G.first.act a (G.second.act b (G.third.act c (X Ω))) = Y Ω

variable (G : Tube S 1) (e : E ≃ₗᵢ[ℂ] Product E)
    (he : ∀ X ∈ A, ∀ Y ∈ B, ∀ x, e (X (Y x)) = rep X Y (e x))
    (hs : ∀ t, 0 ≤ t → ∀ x y, ⟪x, S.T t y⟫_ℂ = ⟪S.T t x, y⟫_ℂ)
    {d R : ℝ} (hd : 0 < d) (hR : 0 < R) (hc : Carries G Ω A B d R)
include he hs hd hR hc

/-- Heat is small on operators with finitely many small matrix elements. -/
theorem heat_small (C : ℝ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ (s : Finset E) (δ : ℝ), 0 < δ ∧ ∀ X ∈ A, ‖X‖ ≤ C → Small s δ X →
      ‖S.T (u / 2) (X Ω)‖ ≤ η := by
  let D := (|C| * ‖Ω‖) ^ 2 + 1
  have hD : 0 < D := by positivity
  let ρ := intervalRate d R ^ 3 * u ^ 3
  have hρ : 0 < ρ := by
    have := intervalRate_pos hd hR
    positivity
  let L := max 0 (Real.log (D / η ^ 2) / ρ)
  have hL : 0 ≤ L := le_max_left _ _
  obtain ⟨s, δ, hδ, h⟩ := product_small (e Ω) C (η := D * Real.exp (-L)) (by positivity)
  refine ⟨s, δ, hδ, fun X hX hn hsm => ?_⟩
  let F (a b c : ℂ) : ℂ := ⟪X Ω, G.orbit (X Ω) 0 a b c⟫_ℂ
  have hx : ‖X Ω‖ ≤ |C| * ‖Ω‖ := (X.le_opNorm Ω).trans
    (mul_le_mul_of_nonneg_right (hn.trans (le_abs_self C)) (norm_nonneg _))
  have hu₀ (x : E) : U.U (1 * 0) x = x := by rw [mul_zero, U.zero]; rfl
  have hb := G.bounded (le_refl ‖X Ω‖) 0
  have hq {f : ℂ → E} (hf : UpperBound f ‖X Ω‖) : UpperBound (fun z => ⟪X Ω, f z⟫_ℂ) D :=
    ⟨(innerSL ℂ (X Ω)).differentiable.comp_differentiableOn hf.hol,
      (innerSL ℂ (X Ω)).continuous.comp_continuousOn hf.cont, fun z hz => by
        refine (norm_inner_le_norm _ _).trans ((mul_le_mul hx ((hf.bound z hz).trans hx)
          (norm_nonneg _) (by positivity)).trans ?_)
        change _ ≤ (|C| * ‖Ω‖) ^ 2 + 1
        rw [← sq]
        exact le_add_of_nonneg_right zero_le_one⟩
  have ht : TubeBound F D := ⟨fun b c => hq (hb.first b c), fun a c ha => hq (hb.second a c ha),
    fun a b ha hb' => hq (hb.third a b ha hb')⟩
  have hbox : BoxDecay F D L d R := by
    obtain ⟨I, J, K, hc⟩ := hc
    refine ⟨I, J, K, fun a ha b hb c hc' => ?_⟩
    obtain ⟨Y, hY, hYn, hy⟩ := hc a ha b hb c hc' X hX
    change ‖⟪X Ω, G.first.act a (G.second.act b (G.third.act c (U.U (1 * 0) (X Ω))))⟫_ℂ‖ ≤ _
    rw [hu₀, hy, ← e.inner_map_map]
    have h₁ := he X hX 1 (one_mem B) Ω
    have h₂ := he 1 (one_mem A) Y hY Ω
    rw [one_apply_eq_self] at h₁ h₂
    rw [h₁, h₂]
    exact h X Y hn (hYn.trans hn) hsm
  have hf := ht.decay hbox hd hR hu hu' hL
  have hv : F (vertical u) (vertical u) (vertical u) = (‖S.T (u / 2) (X Ω)‖ : ℂ) ^ 2 := by
    change ⟪X Ω, G.first.act _ (G.second.act _ (G.third.act _ (U.U (1 * 0) (X Ω))))⟫_ℂ = _
    rw [hu₀, G.diagonal u hu hu', one_mul]
    have ha := S.add (u / 2) (u / 2) (by positivity) (by positivity) (X Ω)
    rw [add_halves] at ha
    rw [ha, hs _ (by positivity), inner_self_eq_norm_sq_to_K]
    rfl
  rw [hv, norm_pow, Complex.norm_real, norm_norm] at hf
  have hl : D * Real.exp (-(L * intervalRate d R ^ 3 * u ^ 3)) ≤ η ^ 2 := by
    have h₁ : Real.log (D / η ^ 2) ≤ L * ρ := by
      rw [← div_le_iff₀ hρ]
      exact le_max_right _ _
    have h₂ : L * intervalRate d R ^ 3 * u ^ 3 = L * ρ := by
      change _ = L * (intervalRate d R ^ 3 * u ^ 3)
      ring
    rw [h₂]
    calc
      _ ≤ D * Real.exp (-Real.log (D / η ^ 2)) := by gcongr
      _ = η ^ 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
  exact (sq_le_sq₀ (norm_nonneg _) hη.le).mp (hf.trans hl)

/-- Along an ultrafilter, heat of a bounded local orbit converges. -/
theorem heat_converges {ι : Type*} (W : Ultrafilter ι) {X : ι → E →L[ℂ] E} (hX : ∀ i, X i ∈ A)
    {C : ℝ} (hn : ∀ i, ‖X i‖ ≤ C) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ y, Tendsto (fun i => S.T (u / 2) (X i Ω)) W (𝓝 y) := by
  have hm (x y : E) : ∃ c, Tendsto (fun i => ⟪X i x, y⟫_ℂ) W (𝓝 c) := by
    have hk : ∀ i, ⟪X i x, y⟫_ℂ ∈ Metric.closedBall (0:ℂ) (|C| * ‖x‖ * ‖y‖) := fun i => by
      rw [mem_closedBall_zero_iff]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((X i).le_opNorm x).trans (mul_le_mul_of_nonneg_right ((hn i).trans (le_abs_self C))
          (norm_nonneg _))) (norm_nonneg _))
    obtain ⟨c, _, hc⟩ := (isCompact_closedBall (0:ℂ) _).ultrafilter_le_nhds
      (W.map fun i => ⟪X i x, y⟫_ℂ) (le_principal_iff.mpr (show ∀ᶠ i in (W : Filter ι), _ from Eventually.of_forall hk))
    exact ⟨c, hc⟩
  choose q hq using hm
  refine cauchy_iff_exists_le_nhds.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun η hη => ?_⟩)
  obtain ⟨s, δ, hδ, h⟩ := heat_small G e he hs hd hR hc (2 * |C|) hu hu' (half_pos hη)
  have hs' : ∀ᶠ i in (W : Filter ι), ∀ x ∈ s, ∀ y ∈ s, ‖⟪X i x, y⟫_ℂ - q x y‖ < δ / 2 :=
    (Finset.eventually_all s).mpr fun x _ => (Finset.eventually_all s).mpr fun y _ => by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (hq x y) _ (half_pos hδ)
  refine ⟨_, image_mem_map hs', ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  have hh := h (X i - X j) (sub_mem (hX i) (hX j)) ((norm_sub_le _ _).trans (by
    linarith [(hn i).trans (le_abs_self C), (hn j).trans (le_abs_self C)])) fun x hx y hy => by
      have h₁ := hi x hx y hy
      have h₂ := hj x hx y hy
      rw [sub_apply, inner_sub_left,
        show ⟪X i x, y⟫_ℂ - ⟪X j x, y⟫_ℂ = (⟪X i x, y⟫_ℂ - q x y) - (⟪X j x, y⟫_ℂ - q x y) by ring]
      exact (norm_sub_le _ _).trans (by linarith)
  rw [sub_apply, map_sub] at hh
  rw [dist_eq_norm]
  exact hh.trans_lt (half_lt_self hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
