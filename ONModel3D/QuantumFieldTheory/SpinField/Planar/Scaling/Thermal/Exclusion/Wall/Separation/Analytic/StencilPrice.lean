module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Annular

/-! The shell is itself a bounded local reading. Summing the
separated two-letter estimates gives a polynomial first prediction
with constants uniform in the chosen physical radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter NonGaussian
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (prediction prediction_smul prediction_nonneg IsBoundedObservable)
open Stress.Fixed.Construction.Displacement (add_mem)
open Stress.Fixed.Construction.Displacement.Odd (bounded_sum)
open Stress.Fixed.Gap.Screen.Flow (card_le prediction_sum)
open Cubature (nodes cell)

variable {ι : Type*} {l : Filter ι} {Z : Experiment ι} {p : ℕ} {Y : ι → Probe}
    {q A C L : ℝ} {f : QFTInfra.Foundation.Point 2 → ℝ} {n : ℕ}

theorem stencil_local (Z : Experiment ι) (hq : 0 < q) {i : ι} (ha : 2 ≤ inner q (Z.N i))
    (hy : DependsOn (Y i) (box (inner q (Z.N i)) : Set Site))
    (ht : ∀ j, DependsOn (Z.T j i) (box (inner q (Z.N i)) : Set Site)) :
    DependsOn (Z.stencil Y (q/2) f i) (box ⌊q*Z.N i⌋₊ : Set Site) := by
  have hh := inner_margin hq ha
  intro σ τ he
  simp only [stencil,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b hb => ?_
  have hu : Y i σ = Y i τ := hy fun _ hx =>
    he _ (Critical.Cut.box_subset (by omega : inner q (Z.N i) ≤ ⌊q*Z.N i⌋₊) hx)
  have hv : QFTInfra.LatticeMaximalCorrelation.shift b (Z.T j i) σ =
      QFTInfra.LatticeMaximalCorrelation.shift b (Z.T j i) τ := by
    apply ht
    intro y hy'
    have hm := add_mem (show b ∈ box ⌈q/2*Z.N i⌉₊ from hb) hy'
    exact he (b+y) (Critical.Cut.box_subset (by omega) hm)
  rw [bead,Pi.smul_apply,Pi.smul_apply,Pi.mul_apply,Pi.mul_apply,hu,hv]

private theorem volume_bound (hq : 0 < q) (hu : q ≤ 1) (hn : 0 < n) :
    ((nodes (q/2) n).card:ℝ) * cell n ≤ 27 := by
  have hl : ⌈q/2*n⌉₊ ≤ n := by
    apply Nat.ceil_le.mpr
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
  have hp : 0 < ⌈q/2*n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hv := (card_le hp).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hl) 3) (by norm_num))
  refine (mul_le_mul_of_nonneg_right hv (by unfold cell; positivity : 0 ≤ cell n)).trans_eq ?_
  unfold cell
  field_simp

private noncomputable def amount (q L A C D u : ℝ) (p : ℕ) :=
  (L/q*u⁻¹^3)*(D^2*(A/(q/10000)^p * (C/(q/10000)^3)))

private theorem amount_scale (hq : 0 < q) (L A C D u : ℝ) (p : ℕ) :
    q^(p+4)*(81*amount q L A C D u p) = 81*amount 1 L A C D u p := by
  unfold amount
  rw [pow_add,div_pow (a := q) (b := 10000) (n := p),div_pow (1:ℝ) 10000 p,one_pow]
  field_simp

theorem stencil_price (ht : Current.BoundedTwist) (hZ : 0 < Z.unit)
    (hn : Tendsto Z.N l atTop) (hL : 0 < L) (hA : 0 < A) (hC : 0 < C)
    (hy : Widths l Z.N p A Y) (hT : ∀ j, Widths l Z.N 3 C (Z.T j)) :
    ∃ B > (0:ℝ), ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ f, Annular q L f →
      ∀ᶠ i in l, IsBoundedObservable (Z.stencil Y (q/2) f i) ∧
        DependsOn (Z.stencil Y (q/2) f i) (box ⌊q*Z.N i⌋₊ : Set Site) ∧
        q^(p+4) * prediction (Z.stencil Y (q/2) f i) ⌊q*Z.N i⌋₊ ≤ B := by
  obtain ⟨D,hD,hb⟩ := two_prices ht
  refine ⟨81*amount 1 L A C D Z.unit p,by unfold amount; positivity,?_⟩
  intro q hq hu f hf
  have hq' : 0 < q/10000 := by positivity
  have hu' : q/10000 ≤ 1 := by linarith
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    ((tendsto_nat_floor_mul_atTop _ hq').comp hn).eventually_ge_atTop 2,
    hy _ hq' hu',eventually_all.mpr fun j => hT j _ hq' hu'] with i hi ha h₁ h₂
  change 2 ≤ inner q (Z.N i) at ha
  have hm j := (h₂ j).1
  refine ⟨stencil_bounded hm h₁.1 _ _,stencil_local Z hq ha h₁.2.1 (fun j => (h₂ j).2.1),?_⟩
  let M := amount q L A C D Z.unit p
  have hM : 0 < M := by unfold M amount; positivity
  have hc : 0 ≤ cell (Z.N i) := by unfold cell; positivity
  have hp (j : Fin 3) (b : Site) (h : b ∈ nodes (q/2) (Z.N i)) :
      prediction (Z.bead (Y i) f i j b) ⌊q*Z.N i⌋₊ ≤ cell (Z.N i) * M := by
    rw [bead,prediction_smul,abs_mul,abs_of_nonneg hc,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ Z.unit⁻¹^3),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    by_cases he : coeff f j (scale (Z.N i) b) = 0
    · simpa [he] using hM.le
    have he' := hb _ _ _ b ha (inner_margin hq ha) h (hf.apart hq hi he)
      _ _ h₁.1 (hm j) h₁.2.1 (h₂ j).2.1
    have hv (a : ℕ) : 0 < (q/10000)^a := pow_pos hq' a
    refine mul_le_mul (mul_le_mul_of_nonneg_right
      ((le_div_iff₀' hq).mpr (hf.bound _ _)) (by positivity))
      (he'.trans (mul_le_mul_of_nonneg_left (mul_le_mul
        ((le_div_iff₀' (hv p)).mpr h₁.2.2) ((le_div_iff₀' (hv 3)).mpr (h₂ j).2.2)
        (prediction_nonneg ..) (by positivity)) (by positivity)))
      (prediction_nonneg ..) (by positivity)
  have hj (j : Fin 3) :
      prediction (∑ b ∈ nodes (q/2) (Z.N i), Z.bead (Y i) f i j b) ⌊q*Z.N i⌋₊ ≤ 27*M := by
    refine (prediction_sum (fun b _ => bead_bounded hm h₁.1 f j b) _).trans ?_
    refine (Finset.sum_le_sum (hp j)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (volume_bound hq hu hi) hM.le
  have hz : prediction (Z.stencil Y (q/2) f i) ⌊q*Z.N i⌋₊ ≤ 81*M := by
    refine (prediction_sum (fun j _ => bounded_sum
      (fun b _ => bead_bounded hm h₁.1 f j b)) _).trans ?_
    rw [Fin.sum_univ_three]
    linarith only [hj 0,hj 1,hj 2]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ q^(p+4))).trans_eq
    (amount_scale hq L A C D Z.unit p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
