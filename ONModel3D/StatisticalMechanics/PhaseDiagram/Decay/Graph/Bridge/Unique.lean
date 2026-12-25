module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.Pi

/-! A finite measure on a cube is determined by its mixed moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal

/-- The unit cube. -/
abbrev Cube (k : ℕ) := Fin k → Icc (0 : ℝ) 1

/-- A monomial on the cube. -/
def monomial {k : ℕ} (p : Fin k → ℕ) : C(Cube k, ℝ) :=
  ⟨fun t => ∏ l, (t l : ℝ) ^ p l, by fun_prop⟩

/-- A coordinate of the cube. -/
def place {k : ℕ} (l : Fin k) : C(Cube k, ℝ) := ⟨fun t => (t l : ℝ), by fun_prop⟩

theorem place_monomial {k : ℕ} (l : Fin k) (p : Fin k → ℕ) :
    place l * monomial p = monomial (p + Pi.single l 1) := by
  ext t
  change (t l : ℝ) * ∏ m, (t m : ℝ) ^ p m = ∏ m, (t m : ℝ) ^ (p m + (Pi.single l 1 : Fin k → ℕ) m)
  simp only [pow_add, Finset.prod_mul_distrib]
  rw [mul_comm, Finset.prod_eq_single_of_mem (f := fun m => (t m : ℝ) ^
    (Pi.single l 1 : Fin k → ℕ) m) l (Finset.mem_univ l) fun m _ hm => by
      rw [Pi.single_eq_of_ne hm, pow_zero], Pi.single_eq_same, pow_one]

theorem functional_zero {k : ℕ} {L : C(Cube k, ℝ) →L[ℝ] ℝ} (h : ∀ p, L (monomial p) = 0) :
    L = 0 := by
  let B := Algebra.adjoin ℝ (range (place (k := k)))
  have hb : B.SeparatesPoints := by
    intro s t hst
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hst
    exact ⟨_, ⟨place l, Algebra.subset_adjoin ⟨l, rfl⟩, rfl⟩, fun he => hl (Subtype.ext he)⟩
  have hz : ∀ F ∈ B, ∀ G : C(Cube k, ℝ), (∀ p, L (G * monomial p) = 0) →
      ∀ p, L (F * G * monomial p) = 0 := by
    intro F hF
    refine Algebra.adjoin_induction (p := fun F _ => ∀ G : C(Cube k, ℝ),
      (∀ p, L (G * monomial p) = 0) → ∀ p, L (F * G * monomial p) = 0) ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨l, rfl⟩ G hG p
      rw [mul_comm (place l) G, mul_assoc, place_monomial]
      exact hG _
    · intro r G hG p
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, map_smul, hG,
        smul_zero]
    · intro F F' _ _ hF hF' G hG p
      rw [add_mul, add_mul, map_add, hF G hG, hF' G hG, add_zero]
    · intro F F' _ _ hF hF' G hG p
      rw [mul_assoc F]
      exact hF _ (hF' G hG) p
  have h₁ : monomial (0 : Fin k → ℕ) = 1 := by ext t; simp [monomial]
  have hc : closure (B : Set C(Cube k, ℝ)) ⊆ {F | L F = 0} :=
    closure_minimal (fun F hF => by
      have he := hz F hF 1 (fun p => by rw [one_mul, h]) 0
      rwa [mul_one, h₁, mul_one] at he) (isClosed_eq L.continuous continuous_const)
  ext F
  exact hc (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hb F)

/-- Integration against a finite measure as a continuous functional. -/
def test {k : ℕ} (μ : Measure (Cube k)) [IsFiniteMeasure μ] : C(Cube k, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun F => ∫ t, F t ∂μ
      map_add' := fun F G => integral_add
        (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c F => integral_const_mul c _ } (μ.real univ) fun F => by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun t => F t) (C := ‖F‖)
      (.of_forall fun t => F.norm_coe_le_norm t)
    rwa [mul_comm] at h

theorem cube_ext {k : ℕ} {μ ν : Measure (Cube k)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ p, ∫ t, monomial p t ∂μ = ∫ t, monomial p t ∂ν) : μ = ν := by
  have hL : test μ - test ν = 0 := functional_zero fun p => sub_eq_zero.mpr (h p)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  exact sub_eq_zero.mp (congrArg (fun L : C(Cube k, ℝ) →L[ℝ] ℝ => L F.toContinuousMap) hL)

/-- A finite measure on the unit cube is determined by its mixed moments. -/
theorem moment_ext {k : ℕ} {μ ν : Measure (Fin k → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, ∀ l, t l ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ t ∂ν, ∀ l, t l ∈ Icc (0 : ℝ) 1)
    (h : ∀ p : Fin k → ℕ, ∫⁻ t, ∏ l, ENNReal.ofReal (t l) ^ p l ∂μ =
      ∫⁻ t, ∏ l, ENNReal.ofReal (t l) ^ p l ∂ν) : μ = ν := by
  let c : (Fin k → ℝ) → Cube k := fun t l => projIcc 0 1 zero_le_one (t l)
  let e : Cube k → Fin k → ℝ := fun t l => t l
  have hc : Measurable c := measurable_pi_iff.mpr fun l =>
    continuous_projIcc.measurable.comp (measurable_pi_apply l)
  have he : Measurable e := measurable_pi_iff.mpr fun l =>
    measurable_subtypeVal.comp (measurable_pi_apply l)
  have hr {ρ : Measure (Fin k → ℝ)} (hρ : ∀ᵐ t ∂ρ, ∀ l, t l ∈ Icc (0 : ℝ) 1) :
      (ρ.map c).map e = ρ := by
    rw [Measure.map_map he hc]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hρ] with t ht
    funext l
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (ht l))
  have hi {ρ : Measure (Fin k → ℝ)} (hρ : ∀ᵐ t ∂ρ, ∀ l, t l ∈ Icc (0 : ℝ) 1) (p : Fin k → ℕ) :
      ∫ t, monomial p t ∂ρ.map c = (∫⁻ t, ∏ l, ENNReal.ofReal (t l) ^ p l ∂ρ).toReal := by
    have h₀ (t : Cube k) : 0 ≤ monomial p t := by
      change 0 ≤ ∏ l, (t l : ℝ) ^ p l
      exact Finset.prod_nonneg fun l _ => pow_nonneg (t l).2.1 _
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun t => monomial p t) (.of_forall h₀)
      (monomial p).continuous.aestronglyMeasurable,
      lintegral_map (monomial p).continuous.measurable.ennreal_ofReal hc]
    refine congrArg ENNReal.toReal (lintegral_congr_ae ?_)
    filter_upwards [hρ] with t ht
    change ENNReal.ofReal (∏ l, (projIcc (0 : ℝ) 1 zero_le_one (t l) : ℝ) ^ p l) = _
    rw [ENNReal.ofReal_prod_of_nonneg fun l _ => pow_nonneg (projIcc _ _ _ _).2.1 _]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [projIcc_of_mem zero_le_one (ht l), ENNReal.ofReal_pow (ht l).1]
  have hm : IsFiniteMeasure (μ.map c) := inferInstance
  have hn : IsFiniteMeasure (ν.map c) := inferInstance
  have hq : μ.map c = ν.map c := cube_ext fun p => by rw [hi hμ, hi hν, h]
  exact (hr hμ).symm.trans ((congrArg (Measure.map e) hq).trans (hr hν))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
