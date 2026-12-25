module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Upper
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Final

/-! Most pairs of double labels are independent, if the double labels averaged with the smooth
source of the inner scale are independent on average. The mass of two double labels never
exceeds the product, so the average controls the number of bad pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory Finset
open Duration (Window unit unit_nonneg)
open Combine (IsShell)
open Tensor (point)
open Threshold (BoundaryState)
open Ratio (relative)
open Ratio.Far (seed seed_apply box_quarter total)
open Decay.Graph.State (mass)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {a b C : ℝ}

/-- The double labels averaged with the smooth source of the inner scale are independent on
average, in the units of the second charge. -/
def Average (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Paired i j ν fun m n => ∀ W, IsShell i j ν a b C (2 ^ n) W →
    (∑ y ∈ box (2 ^ m), seed (2 ^ m) y * mass i j ν W {unit y, unit y}) ^ 2 -
      ∑ y ∈ box (2 ^ m), ∑ y' ∈ box (2 ^ m), seed (2 ^ m) y * seed (2 ^ m) y' *
        mass i j ν W {unit y, unit y, unit y', unit y'} ≤ ε * relative i j ν m ^ 2

theorem seed_lower {r : ℕ} (hr : 1 ≤ r) {x : Site} (hx : x ∈ box (r / 4)) :
    1 / (27 * (r : ℝ) ^ 3) ≤ seed r x := by
  have hx' : x ∈ box r := Ratio.box_mono (Nat.div_le_self _ _) hx
  rw [seed_apply, ite_eq_left hx', box_quarter r hx]
  have h1 : total r ≤ 27 * (r : ℝ) ^ 3 := by
    calc total r ≤ ∑ _x ∈ box r, (1 : ℝ) := sum_le_sum fun y _ => Radial.cutoff_le_one _ y
      _ = (2 * (r : ℝ) + 1) ^ 3 := by rw [sum_const, nsmul_one, Radial.card_box]
      _ ≤ (3 * (r : ℝ)) ^ 3 := by
          have : (1 : ℝ) ≤ r := by exact_mod_cast hr
          gcongr
          linarith
      _ = _ := by ring
  exact one_div_le_one_div_of_le (lt_of_lt_of_le one_pos (Ratio.Far.total_lower r).1) h1

theorem shell_quarter (hb : b ≤ 1 / 8) {R : ℕ} (hR : 0 < R) {y : Site} (hy : y ∈ shell a b R) :
    y ∈ box (R / 4) := by
  have h1 := ((mem_shell hR).mp hy).2
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  refine Radial.mem_box_iff.mpr (Radial.rad_le_iff.mpr fun k => ?_)
  have h2 := (PiLp.norm_apply_le (point R y) k).trans (h1.trans hb)
  have h3 : ‖point R y k‖ = |(y k : ℝ)| / R := by
    simp [point, Real.norm_eq_abs]
  rw [h3, div_le_iff₀ hR'] at h2
  have h4 : ((y k).natAbs : ℝ) * 8 ≤ R := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith
  have h5 : (y k).natAbs * 8 ≤ R := by exact_mod_cast h4
  omega

/-- Most pairs of double labels are independent. -/
theorem pairs_of_average (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1 / 8)
    (hA : Average i j ν a b C) :
    Pairs i j ν a b C := by
  intro δ hδ
  have hn := Frame.newtonian hN h hij hq
  have hf : Chain.IsFree i j ν := ⟨hn, Frame.wick hN h hij hq⟩
  have hr := Chain.regular hN h hij hf
  have hbd := Chain.bounded h hij hr hf
  have hnull := Chain.null h hij hbd hf
  have he := Chain.expansion h hij hf hr hnull (Chain.collar_mean h hij hbd hf)
  have hpos := Chain.positive h hij hr hbd hnull he
  obtain ⟨θ, hθ, hsec⟩ := Leg.second_arm h hij hf hr hnull he hpos (half_pos ha) (2 * b) (2 * C)
  have hb0 : 0 < b := ha.trans hab
  set η := min (min (a / 2) b) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (lt_min (half_pos ha) hb0) (by norm_num)
  obtain ⟨M₁, n₁, hres⟩ := response_close h hij hn b C ha 1 hη0
  set ε := δ ^ 2 * θ ^ 2 / 11664 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, κ₁, hκ₁, M₂, n₂, hav⟩ := (hA ε hε0).and hsec
  refine ⟨δ₁, hδ₁, κ₁, hκ₁, max M₁ M₂, max n₁ n₂, fun m hm n hmn hs hu W hW => ?_⟩
  obtain ⟨hav, hsec⟩ := hav m ((le_max_right _ _).trans hm) n (by omega) hs hu
  have hav := hav W hW
  have hres := hres m ((le_max_left _ _).trans hm) n (by omega) W hW
  set R := 2 ^ m with hRdef
  have hR : 1 ≤ R := Nat.one_le_two_pow
  set v : ℝ := (R : ℝ) ^ 3 with hv
  have hv0 : 0 < v := by positivity
  set c := relative i j ν m with hc
  have hc0 : 0 < c := div_pos (Growth.double_pos h hij _)
    (mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij _))
  set S := shell a b R
  set s := seed R
  set F : Site → ℝ := fun y => mass i j ν W {unit y, unit y}
  set G : Site → Site → ℝ := fun y y' => mass i j ν W {unit y, unit y, unit y', unit y'}
  have hF0 (y : Site) : 0 ≤ F y := by
    have := pair_nonneg h hij hW.nonneg {y, y}
    simpa [F] using this
  have hD (y y' : Site) : 0 ≤ F y * F y' - G y y' :=
    sub_nonneg.mpr (pair_le h hij hW.nonneg y y')
  have hs0 (y : Site) : 0 ≤ s y := Ratio.Far.seed_nonneg R y
  -- the lower bound of the double marks on the shell
  have hlow {y : Site} (hy : y ∈ S) : θ * c / 4 ≤ F y := by
    have hy1 : ‖point R y‖ ≤ 1 := ((mem_shell (by omega)).mp hy).2.trans (hb.trans (by norm_num))
    obtain ⟨h1, h2⟩ := hres y hy1
    have h4 : (1 / 2 : ℝ) ≤ Duration.two i j ν (unit y) W := by
      have := (abs_le.mp h1).1
      have : η ≤ 1 / 2 := min_le_right _ _
      linarith
    have h3 := pole_lower h hW (h2.trans (min_le_left _ _)) h4 (mul_pos hθ hc0).le hsec
    exact h3
  have hsl {y : Site} (hy : y ∈ S) : 1 / (27 * v) ≤ s y := seed_lower hR (shell_quarter hb (by omega) hy)
  -- the sum over all pairs
  have htot : ∑ y ∈ box R, ∑ y' ∈ box R, s y * s y' * (F y * F y' - G y y') ≤ ε * c ^ 2 := by
    have e1 : (∑ y ∈ box R, s y * F y) ^ 2 = ∑ y ∈ box R, ∑ y' ∈ box R, s y * s y' * (F y * F y') := by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by ring
    have e2 : ∑ y ∈ box R, ∑ y' ∈ box R, s y * s y' * (F y * F y' - G y y') =
        ∑ y ∈ box R, ∑ y' ∈ box R, s y * s y' * (F y * F y') -
          ∑ y ∈ box R, ∑ y' ∈ box R, s y * s y' * G y y' := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by rw [← sum_sub_distrib]; exact sum_congr rfl fun y' _ => by ring
    rw [e2, ← e1]
    exact hav
  classical
  set T := (S ×ˢ S).filter fun p => G p.1 p.2 < (1 - δ) * (F p.1 * F p.2)
  have hTsub : T ⊆ box R ×ˢ box R := fun p hp => by
    obtain ⟨h1, -⟩ := mem_filter.mp hp
    obtain ⟨h2, h3⟩ := mem_product.mp h1
    exact mem_product.mpr ⟨Ratio.box_mono (Nat.div_le_self _ _) (shell_quarter hb (by omega) h2),
      Ratio.box_mono (Nat.div_le_self _ _) (shell_quarter hb (by omega) h3)⟩
  have hbad (p : Site × Site) (hp : p ∈ T) :
      1 / (27 * v) ^ 2 * (δ * (θ * c / 4) ^ 2) ≤ s p.1 * s p.2 * (F p.1 * F p.2 - G p.1 p.2) := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    obtain ⟨h3, h4⟩ := mem_product.mp h1
    have h5 := hlow h3
    have h6 := hlow h4
    have h7 : δ * (θ * c / 4) ^ 2 ≤ F p.1 * F p.2 - G p.1 p.2 := by
      have : (θ * c / 4) ^ 2 ≤ F p.1 * F p.2 := by
        rw [sq]
        exact mul_le_mul h5 h6 (by positivity) (hF0 _)
      nlinarith
    have h8 : 1 / (27 * v) ^ 2 ≤ s p.1 * s p.2 := by
      rw [sq, ← one_div_mul_one_div]
      exact mul_le_mul (hsl h3) (hsl h4) (by positivity) (hs0 _)
    exact mul_le_mul h8 h7 (by positivity) (mul_nonneg (hs0 _) (hs0 _))
  have hsum : (T.card : ℝ) * (1 / (27 * v) ^ 2 * (δ * (θ * c / 4) ^ 2)) ≤ ε * c ^ 2 := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum T _ _ hbad).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg hTsub fun p _ _ =>
      mul_nonneg (mul_nonneg (hs0 _) (hs0 _)) (hD _ _)).trans ?_
    rw [sum_product]
    exact htot
  have hk : 0 < 1 / (27 * v) ^ 2 * (δ * (θ * c / 4) ^ 2) := by positivity
  have hfin : (T.card : ℝ) ≤ ε * c ^ 2 / (1 / (27 * v) ^ 2 * (δ * (θ * c / 4) ^ 2)) :=
    (le_div_iff₀ hk).mpr hsum
  refine hfin.trans (le_of_eq ?_)
  rw [hε]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
