module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.FromFilter
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.FromFilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a fixed stride the cancellation estimate gives analytic
interpolants with an arbitrarily small exponential budget. The
mass threshold is fixed before choosing the thermal row. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Finset Set Real
open Lower.Duality (Inside Outside sparse_interpolant residual residual_cancellation)
open Light.Frequency (displacedSample)

/-- Interpolate the two time orders at a single fixed heat depth. -/
def Interpolation (β : Band) (s N : ℕ)
    (h H γ ε : ℝ) (T S : Whole β →L[ℂ] Whole β) (x y : Whole β) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Lower.Crossing.box (-h) h H) ∧
    (∀ z ∈ Lower.Crossing.box (-h) h H, ‖f z‖ ≤ Real.exp (ε*(N:ℝ))) ∧
    ∀ j : ℤ, j ≠ 0 → (j.natAbs:ℝ) ≤ h*(N:ℝ) →
      ‖f ((j:ℂ)/N) - displacedSample (step β) T S x y (s*N) j‖ ≤ Real.exp (-γ*(N:ℝ))

/-- The square may shrink when the allowed exponential growth rate shrinks.
All rates in the interpolation test are measured relative to that square. -/
def SparseEstimate : Prop :=
  ∀ (a b : ℂ) (δ : ℝ), 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ (s : ℕ) (h : ℝ), 0 < s ∧ 0 < h ∧ h ≤ 1/8 ∧
      ∀ K : ℝ, 0 < K → ∃ η : ℝ, 0 < η ∧ ∀ᶠ r : ℝ in atTop,
      ∀ β : Band, r * Thermal.m β < η →
      ∀ B E : Finset Sweep.Site, Inside a b r B → Outside a b δ r E →
        ∀ T S, Edge.Fixed β B K T → Edge.Fixed β E K S →
          ∀ x y : Whole β, ‖x‖ ≤ K → ‖y‖ ≤ K →
            Interpolation β s (⌊r⌋₊+1) h h (2*h) (ε*h) T S x y

private theorem sample_bound (β : Band) {K : ℝ} (hK : 0 ≤ K)
    {T S : Whole β →L[ℂ] Whole β} (hT : ‖T‖ ≤ K) (hS : ‖S‖ ≤ K)
    {x y : Whole β} (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) (L : ℕ) (j : ℤ) :
    ‖displacedSample (step β) T S x y L j‖ ≤ K^4 := by
  let A := step β
  have hmul {R Q : Whole β →L[ℂ] Whole β} {r q : ℝ}
      (hr : ‖R‖ ≤ r) (hq : ‖Q‖ ≤ q) : ‖R*Q‖ ≤ r*q := by
    change ‖R.comp Q‖ ≤ r*q
    exact (R.opNorm_comp_le Q).trans
      (mul_le_mul hr hq (norm_nonneg Q) ((norm_nonneg R).trans hr))
  have hp (n : ℕ) : ‖A^n‖ ≤ 1 := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ]
      simpa only [one_mul] using hmul ih (step_norm β)
  have hread {T S : Whole β →L[ℂ] Whole β} (hT : ‖T‖ ≤ K) (hS : ‖S‖ ≤ K)
      (a b c : ℕ) : ‖inner ℂ x ((A^a*T*A^b*S*A^c) y)‖ ≤ K^4 := by
    have hop : ‖A^a*T*A^b*S*A^c‖ ≤ K*K := by
      simpa only [one_mul,mul_one] using hmul (hmul (hmul (hmul (hp a) hT) (hp b)) hS) (hp c)
    have hact : ‖(A^a*T*A^b*S*A^c) y‖ ≤ K*K*K :=
      ((A^a*T*A^b*S*A^c).le_opNorm y).trans
        (mul_le_mul hop hy (norm_nonneg _) (mul_nonneg hK hK))
    calc
      _ ≤ ‖x‖*‖(A^a*T*A^b*S*A^c) y‖ := norm_inner_le_norm _ _
      _ ≤ K*(K*K*K) := mul_le_mul hx hact (norm_nonneg _) hK
      _ = _ := by ring
  by_cases h : 0 ≤ j
  · simpa only [displacedSample,ite_eq_left h,A] using hread hT hS (L-j.natAbs) j.natAbs L
  · simpa only [displacedSample,ite_eq_right h,A] using hread hS hT L j.natAbs (L-j.natAbs)

/-- At a sufficiently large fixed stride the interpolation cost fits any
positive exponential budget, while cancellation controls the signed grid. -/
theorem sparse (hfilter : Strip.FilterEstimate) : SparseEstimate := by
  intro a b δ hδ ε hε
  obtain ⟨H,hH⟩ := exists_nat_gt (max 4 (14400/ε : ℝ))
  have hH₄ : 4 ≤ H := by
    have : (4 : ℝ) ≤ H := (le_max_left _ _).trans hH.le
    exact_mod_cast this
  have hHp : 0 < H := by omega
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hHp
  have hbudget : 900 ≤ (ε/16)*(H : ℝ) := by
    have hl := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hH)
    linarith only [show 14400 < ε*(H : ℝ) by simpa only [mul_comm ε] using hl]
  obtain ⟨s,hs,he⟩ := hfilter a b δ hδ H hHp
  obtain ⟨κ,hκest,hκ⟩ := (he.and (Ioo_mem_nhdsGT (show 0 < (1 : ℝ) by norm_num))).exists
  let h := κ/8
  have hh : 0 < h := div_pos hκ.1 (by norm_num)
  have hh' : h ≤ 1/8 := div_le_div_of_nonneg_right hκ.2.le (by norm_num)
  refine ⟨s,h,hs,hh,hh',fun K hK => ?_⟩
  have hArg : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have he₁ := (tendsto_exp_atTop.comp (hArg.const_mul_atTop hh)).eventually_ge_atTop (K^4)
  have hSlope : 0 < ε*h/2 := by positivity
  have he₂ := (tendsto_exp_atTop.comp (hArg.const_mul_atTop hSlope)).eventually_ge_atTop (K^4)
  obtain ⟨η,hη,hκest⟩ := hκest K hK
  refine ⟨η,hη,?_⟩
  filter_upwards [hκest,eventually_ge_atTop (2 : ℝ),
    (hArg.const_mul_atTop hκ.1).eventually_ge_atTop (2*(H : ℝ)),he₁,he₂]
    with r hr hr₂ hrH hK₁ hK₂ β hβ B E hB hE T S hT hS x y hx hy
  change K^4 ≤ exp (h*r) at hK₁
  change K^4 ≤ exp ((ε*h/2)*r) at hK₂
  have hr₀ : 0 ≤ r := by linarith only [hr₂]
  let n := ⌊κ*r/(H : ℝ)⌋₊
  let M := H*n
  let N := ⌊r⌋₊+1
  let L := s*N
  have hMC : (M : ℝ) = (H : ℝ)*n := Nat.cast_mul H n
  have hN : 0 < N := by dsimp only [N]; omega
  have hN₁ : r ≤ (N : ℝ) := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one r).le
  have hN₂ : (N : ℝ) ≤ r+1 := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using
      add_le_add (Nat.floor_le hr₀) (le_refl (1 : ℝ))
  have hM₁ : κ*r/2 ≤ (M : ℝ) := by
    have hn' : κ*r < ((n : ℝ)+1)*(H : ℝ) :=
      (div_lt_iff₀ hHr).mp (Nat.lt_floor_add_one (κ*r/(H : ℝ)))
    rw [hMC]
    linarith only [show κ*r < (H : ℝ)*n+(H : ℝ) by linarith only [hn'],hrH]
  have hM₂ : (M : ℝ) ≤ κ*r := by
    have hn' : (n : ℝ) ≤ κ*r/(H : ℝ) :=
      Nat.floor_le (div_nonneg (mul_nonneg hκ.1.le hr₀) hHr.le)
    rw [hMC,mul_comm (H : ℝ)]
    exact (le_div_iff₀ hHr).mp hn'
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn
    rw [hMC,hn,Nat.cast_zero,mul_zero] at hM₁
    have hκr := mul_pos hκ.1 (show 0 < r by linarith only [hr₂])
    linarith only [hM₁,hκr]
  have hL : ⌊r*(s : ℝ)⌋₊ ≤ L := by
    have h' : (⌊r*(s : ℝ)⌋₊ : ℝ) ≤ (L : ℝ) := by
      rw [show (L : ℝ) = (N : ℝ)*s by simp only [L,Nat.cast_mul,mul_comm]]
      exact (Nat.floor_le (mul_nonneg hr₀ (Nat.cast_nonneg _))).trans
        (mul_le_mul_of_nonneg_right hN₁ (Nat.cast_nonneg _))
    exact_mod_cast h'
  have hreserve : 2*h*(N : ℝ)+h*r ≤ (M : ℝ) := by
    calc
      _ ≤ 2*h*(r+1)+h*r := add_le_add
        (mul_le_mul_of_nonneg_left hN₂ (by positivity)) le_rfl
      _ ≤ 4*h*r := by linarith only [mul_le_mul_of_nonneg_left hr₂ hh.le]
      _ = κ*r/2 := by dsimp only [h]; ring
      _ ≤ _ := hM₁
  have hsize : 2*h*(N : ℝ) ≤ (H : ℝ)*n := by
    rw [← hMC]
    linarith only [hreserve,mul_nonneg hh.le hr₀]
  have hdeg : 900*(n : ℝ) ≤ (ε*h/2)*r := by
    calc
      _ ≤ (ε/16)*(M : ℝ) := by
        rw [hMC]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg n)
      _ ≤ (ε/16)*(κ*r) := mul_le_mul_of_nonneg_left hM₂ (by positivity)
      _ = _ := by dsimp only [h]; ring
  have hgrowth : exp (900*(n : ℝ))*K^4 ≤ exp ((ε*h)*(N : ℝ)) := by
    refine (mul_le_mul (exp_le_exp.mpr hdeg) hK₂ (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hN₁ (mul_pos hε hh).le])
  let f := displacedSample (step β) T S x y L
  have hf : ∀ j : ℤ, ‖f j‖ ≤ K^4 :=
    sample_bound β hK.le (hT.bound β) (hS.bound β) hx hy L
  have hres (j : ℤ) (hj : j.natAbs ≤ 100*(H*n)) :
      ‖residual n H j f‖ ≤ exp (-(2*h)*(N : ℝ)) := by
    calc
      _ ≤ ‖x‖*(K*K*exp (-(M : ℝ))*‖y‖) :=
        hr β hβ M L hM₁ hM₂ hL B E hB hE T S hT hS _ (residual_cancellation hn hH₄ hj) x y
      _ ≤ K*(K*K*exp (-(M : ℝ))*K) := mul_le_mul hx
        (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity) hK.le
      _ = K^4*exp (-(M : ℝ)) := by ring
      _ ≤ exp (h*r)*exp (-(M : ℝ)) := mul_le_mul_of_nonneg_right hK₁ (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by linarith only [hreserve])
  exact sparse_interpolant hn hHp hN hsize (by positivity) hf hgrowth hres

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
