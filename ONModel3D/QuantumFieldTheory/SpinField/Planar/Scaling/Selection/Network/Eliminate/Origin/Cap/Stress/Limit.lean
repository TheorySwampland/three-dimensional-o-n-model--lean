module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Grid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The strain of a stream paired with the lattice tensor and a product of
moving windows converges to the pairing at the scaling law. The root sum
becomes an integral over the place of the tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Stress (position strain)
open Stress.Fixed (Observable contraction)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Quadrature.tile Quadrature.position_tendsto)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Motion)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Rigid.Special.Axis.Divergence.Field (values Moderate still)
open Selection.Observation.Estimate.Discrete.Change (net_translates Translates)
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential pairing velocity)
open Selection.Observation.Estimate.Ward.Radial (cell)
open Selection.Observation.Estimate.Ward.Detector (point)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Law (measured)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2} {n : ℕ → ℕ}
    {a : Spacing} {M : ℝ} (W : Grid.Window) (H : Grid.Marks) (k : ℕ)
    {m : ℕ} (l : Fin m → Fin 2) {g : ℕ → Fin m → RealTest} {f : Fin m → RealTest}

/-- The product of the field on the given windows. -/
def product (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing) (l : Fin m → Fin 2)
    (g : Fin m → RealTest) : Observable := fun σ => ∏ i, field S z b (l i) σ (g i)

/-- The same product on the continuum field. -/
def product₀ (l : Fin m → Fin 2) (f : Fin m → RealTest) (ω : Field 2) : ℝ :=
  ∏ i, ω (componentTest (l i) (f i))

theorem moderate_product : Moderate (fun y : Fin m → ℝ => ∏ i, y i) :=
  moderate_prod Finset.univ fun i _ => moderate_coord i

theorem product_values (b : Spacing) (g : Fin m → RealTest) (σ : SpinConfiguration 2) :
    product S z b l g σ = ∏ i, values l g ((z b).val • S b σ) i := rfl

theorem pair_bound {X Y : Observable} {B D : ℝ} (hB : 0 ≤ B)
    (hX : MemLp X 2 ν.toMeasure) (hY : MemLp Y 2 ν.toMeasure)
    (hb : (∫ σ, X σ ^ 2 ∂ν.toMeasure) ≤ B^2) (hd : (∫ σ, Y σ ^ 2 ∂ν.toMeasure) ≤ D) :
    |∫ σ, X σ * Y σ ∂ν.toMeasure| ≤ B * √D := by
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt hX.integrable_sq hY.integrable_sq).trans ?_
  exact mul_le_mul ((Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq hB)) (Real.sqrt_le_sqrt hd)
    (Real.sqrt_nonneg _) hB

theorem field_continuous (hS : IsRawField S) (b : Spacing) (c : Fin 2) {g : RealTest}
    (hg : HasCompactSupport ⇑g) : Continuous fun σ => field S z b c σ g := by
  let s := (finite_position_support b hg).toFinset
  have he : (fun σ => field S z b c σ g) = fun σ : SpinConfiguration 2 =>
      ∑ x ∈ s, b.val^3 * (g (position b x) * ((z b).val * (σ x).val c)) := by
    funext σ
    rw [field_sum hS]
    refine tsum_eq_sum fun x hx => ?_
    have h₀ : g (position b x) = 0 := by
      by_contra h
      exact hx ((finite_position_support b hg).mem_toFinset.mpr h)
    rw [h₀,zero_mul,mul_zero]
  rw [he]
  fun_prop

theorem product_continuous (hS : IsRawField S) (b : Spacing) {g : Fin m → RealTest}
    (hg : ∀ i, HasCompactSupport ⇑(g i)) : Continuous (product S z b l g) :=
  continuous_finsetProd _ fun i _ => field_continuous hS b (l i) (hg i)

theorem memLp_continuous {Y : Observable} (hY : Continuous Y) : MemLp Y 2 ν.toMeasure := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hY.continuousOn
  exact MemLp.of_bound hY.measurable.aestronglyMeasurable C (.of_forall fun σ => hC σ (Set.mem_univ σ))

/-- The bound for the pairing with one translated entry. -/
theorem entry_moment (hν : IsFreeBoundaryState betaChi ν) (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)
    {p : ℕ} (hp : 0 < p) (ha : 4 ≤ (p:ℝ)*a.val) (v : Site) (i j : Fin 3) :
    let X : Observable := fun σ => (p:ℝ)^3 * move v (fun σ => Grid.Net.reading W ν H k ((p:ℝ)*a.val) M σ i j) σ
    MemLp X 2 ν.toMeasure ∧
      (∫ σ, X σ ^ 2 ∂ν.toMeasure) ≤ (Grid.entryPrice W k 2 * a.val⁻¹^3 * M^24)^2 := by
  intro X
  obtain ⟨r,hr⟩ := exists_nat_ge ‖v‖
  have h := net_translates hν W H hg ha hM r v (mem_box_norm.mpr hr) i j
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
  refine ⟨h.inBox.memLp.const_mul _,?_⟩
  have hs : (∫ σ, X σ ^ 2 ∂ν.toMeasure) = ((p:ℝ)^3)^2 *
      ∫ σ, (move v (fun σ => Grid.Net.reading W ν H k ((p:ℝ)*a.val) M σ i j) σ)^2 ∂ν.toMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => mul_pow _ _ _)
  rw [hs]
  refine (mul_le_mul_of_nonneg_left (h.moment ν (Or.inl rfl)) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  rw [mul_inv,mul_pow]
  field_simp

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hn : Tendsto n atTop atTop)
    (hl : HasFieldLimit atTop (fun u => law ν S z (mesh (n u))) μ)

include hν hS hl in
/-- The second moments of the moving products stay bounded. -/
theorem product_moment (hm : ∀ i, Motion (fun u => g u i) (f i)) :
    ∃ D : ℝ, ∀ᶠ u in atTop, (∫ σ, product S z (mesh (n u)) l (g u) σ ^ 2 ∂ν.toMeasure) ≤ D := by
  have h := moving l hν hS hl hm (moderate_mul moderate_product moderate_product)
  obtain ⟨D,hD⟩ := h.isBoundedUnder_le.eventually_le
  refine ⟨D,hD.mono fun u hu => le_trans (le_of_eq ?_) hu⟩
  exact integral_congr_ae (.of_forall fun σ => sq _)

include hν hS hl in
/-- The moving products approach the products with the limiting windows. -/
theorem product_near (hm : ∀ i, Motion (fun u => g u i) (f i)) :
    Tendsto (fun u => ∫ σ, (product S z (mesh (n u)) l (g u) σ -
      product S z (mesh (n u)) l f σ) ^ 2 ∂ν.toMeasure) atTop (𝓝 0) := by
  let q (y : Fin m ⊕ Fin m → ℝ) : ℝ := (∏ i, y (.inl i)) - ∏ i, y (.inr i)
  have hq : Moderate q := moderate_sub (moderate_prod Finset.univ fun i _ => moderate_coord (Sum.inl i))
    (moderate_prod Finset.univ fun i _ => moderate_coord (Sum.inr i))
  have h := moving (g := fun u => Sum.elim (g u) f) (f := Sum.elim f f) (Sum.elim l l) hν hS hl
    (by rintro (i | i); exacts [hm i,still (hm i).compact]) (moderate_mul hq hq)
  have hz (ω : Field 2) : q (values (Sum.elim l l) (Sum.elim f f) ω) = 0 := sub_self _
  simp only [hz,mul_zero,integral_zero] at h
  refine h.congr fun u => integral_congr_ae (.of_forall fun σ => ?_)
  exact (sq _).symm

/-- The lattice tensor of the width `a` has the weak limit `T` against all
functions of polynomial growth of finitely many field values. -/
def Reads (ν : Grid.Law) (S : LatticeFamily) (z : Spacing → Spacing) (μ : FieldLaw 2) (n : ℕ → ℕ)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (a : Spacing) (M : ℝ)
    (T : Point 2 → Fin 3 → Fin 3 → Stress.Shear.Net.Space μ) : Prop :=
  ∀ {L : Type} [Fintype L] (col : L → Fin 2) (g : L → RealTest) {v : ℕ → Site} {x : Point 2},
    Tendsto (fun u => position (mesh (n u)) (v u)) atTop (𝓝 x) → (∀ l, HasCompactSupport ⇑(g l)) →
      ∀ {h : (L → ℝ) → ℝ}, Moderate h → ∀ i j : Fin 3,
        Tendsto (fun u => (n u:ℝ)^3 * ∫ σ, move (v u)
          (fun σ => Grid.Net.reading W ν H k ((n u:ℝ)*a.val) M σ i j) σ *
            h (values col g ((z (mesh (n u))).val • S (mesh (n u)) σ)) ∂ν.toMeasure) atTop
          (𝓝 (∫ ω, T x i j ω * h (values col g ω) ∂μ.toMeasure))

variable {T : Point 2 → Fin 3 → Fin 3 → Stress.Shear.Net.Space μ} (hT : Reads ν S z μ n W H k a M T)
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)

include hν hS hn hl hT hg hM in
/-- One entry of the tensor against a product of moving windows. -/
theorem weak_product (hm : ∀ i, Motion (fun u => g u i) (f i)) {v : ℕ → Site} {x : Point 2}
    (hv : Tendsto (fun u => position (mesh (n u)) (v u)) atTop (𝓝 x)) (i j : Fin 3) :
    Tendsto (fun u => (n u:ℝ)^3 * ∫ σ, move (v u)
        (fun σ => Grid.Net.reading W ν H k ((n u:ℝ)*a.val) M σ i j) σ *
        product S z (mesh (n u)) l (g u) σ ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, T x i j ω * product₀ l f ω ∂μ.toMeasure)) := by
  have h₁ := hT l f hv (fun i => (hm i).compact) moderate_product i j
  let B := Grid.entryPrice W k 2 * a.val⁻¹^3 * M^24
  have hB : 0 ≤ B := by
    have := Grid.entryPrice_pos W hg 2
    have := a.property
    have : 0 ≤ a.val⁻¹ := inv_nonneg.mpr a.property.le
    positivity
  have h₂ := ((product_near l hν hS hl hm).sqrt).const_mul B
  rw [Real.sqrt_zero,mul_zero] at h₂
  have hℓ : ∀ᶠ u in atTop, 4 ≤ (n u:ℝ)*a.val :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const a.property).eventually_ge_atTop 4
  have h₃ : Tendsto (fun u => (n u:ℝ)^3 * ∫ σ, move (v u)
      (fun σ => Grid.Net.reading W ν H k ((n u:ℝ)*a.val) M σ i j) σ *
        (product S z (mesh (n u)) l (g u) σ - product S z (mesh (n u)) l f σ) ∂ν.toMeasure)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h₂
    filter_upwards [hℓ,hn.eventually (eventually_gt_atTop 0)] with u hu hu'
    have h := entry_moment W H k hν hg hM hu' hu (v u) i j
    have hY : MemLp (fun σ => product S z (mesh (n u)) l (g u) σ - product S z (mesh (n u)) l f σ)
        2 ν.toMeasure := memLp_continuous ((product_continuous l hS _ fun i => (hm i).support u).sub
          (product_continuous l hS _ fun i => (hm i).compact))
    have hb := pair_bound hB h.1 hY h.2 le_rfl
    rw [Real.norm_eq_abs,← integral_const_mul]
    simpa only [mul_assoc] using hb
  have h₄ := h₁.add h₃
  rw [add_zero] at h₄
  refine h₄.congr' ?_
  filter_upwards [hℓ,hn.eventually (eventually_gt_atTop 0)] with u hu hu'
  obtain ⟨r,hr⟩ := exists_nat_ge ‖v u‖
  have hX : MemLp (move (v u) fun σ => Grid.Net.reading W ν H k ((n u:ℝ)*a.val) M σ i j) 2
    ν.toMeasure := (net_translates hν W H hg hu hM r (v u) (mem_box_norm.mpr hr) i j).inBox.memLp
  have hi {Y : Observable} (hY : Continuous Y) := hX.integrable_mul (memLp_continuous (ν := ν) hY)
  have hc₁ := product_continuous (z := z) l hS (mesh (n u)) fun i => (hm i).support u
  have hc₂ := product_continuous (z := z) l hS (mesh (n u)) fun i => (hm i).compact
  rw [← mul_add]
  refine congrArg (_ * ·) ?_
  refine (integral_add (hi hc₂) (hi (hc₁.sub hc₂))).symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
  change move (v u) _ σ * product S z _ l f σ + move (v u) _ σ * (_ - _) = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
