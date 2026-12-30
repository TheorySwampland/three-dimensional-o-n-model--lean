module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Mean
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A superposition of tables in a small ball whose radial vectors cancel is
almost invisible at a distance. Only the prices of the tables and the total
radial vector enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured Growth normalizedKernel normalized_twoPoint)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (UnitRadius flow flow_contract)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ b : ℝ}

/-- A functional which sees tables in a ball only through their price at its
boundary. -/
structure Sees (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) (R B : ℝ)
    (f : Table →ₗ[ℝ] ℝ) : Prop where
  nonneg : 0 ≤ B
  bound : ∀ {Z : Table} {A : ℝ}, Z ∈ Clean (ball 0 R) → Priced hν F p Q Z R A → |f Z| ≤ B*A

/-- Tables of the unit frame with a common price. -/
structure Tame (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) (Δ A : ℝ)
    (Z : Table) : Prop where
  clean : Z ∈ Clean (Inner 0 unit)
  moved : Table.Moved hν F p Q Δ Z 0 unit A
  priced : Priced hν F p Q Z 1 A

theorem Tame.combine {hν : IsFreeBoundaryState betaChi ν} {A : ℝ} {Z Y : Table} (hZ : Tame hν F p Q Δ A Z)
    (hY : Tame hν F p Q Δ A Y) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a + c = 1) :
    Tame hν F p Q Δ A (a • Z + c • Y) := by
  have h₁ : |a| * A + |c| * A = A := by rw [abs_of_nonneg ha,abs_of_nonneg hc,← add_mul,h,one_mul]
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hZ.clean) (Submodule.smul_mem _ _ hY.clean),?_,?_⟩
  · have := (hZ.moved.smul a).add (hY.moved.smul c)
    rwa [h₁] at this
  · have := (hZ.priced.smul a).add (hY.priced.smul c)
    rwa [h₁] at this

/-- One table seen from a distance. -/
theorem seen (hν : IsFreeBoundaryState betaChi ν) (hb : 0 ≤ b) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 → Measured ν F p →
      Q ∈ clusterLaws ν F p → Scales Q Δ → System Q Δ → ∀ {R B : ℝ} {f : Table →ₗ[ℝ] ℝ}, Sees hν F p Q R B f →
        ∀ {e A : ℝ}, 0 < e → 2*e < R → 0 ≤ A → ∀ {Z : Table}, Tame hν F p Q Δ A Z →
          |f (stretch Δ e Z)| ≤ B*C*(A*(e/R)^b + ‖Table.state (normalizedKernel Q) Δ Z‖) := by
  obtain ⟨C,hC,hc⟩ := rest_power hν hb
  refine ⟨C*32^b,by positivity,?_⟩
  intro F p Q Δ hS hp hw hQ hs s R B f hf e A he hR hA Z hZ
  obtain ⟨_,hgrow⟩ := Growth.of_twist hν Current.bounded_twist
  have hU := normalized_twoPoint hν hS hp hQ (hgrow.unit hν hS hp hQ) hs
  have hR₀ : 0 < R := by linarith only [he,hR]
  let x := Table.state (normalizedKernel Q) Δ Z
  let t := e/(32*R)
  have ht : 0 < t := by unfold t; positivity
  have htb : 0 < t^b := Real.rpow_pos_of_pos ht b
  have hfall : Falls Q Δ b t (‖x‖/t^b) Z := by
    intro r hr hu
    refine (flow_contract s.geometry.conformal s.geometry.bounded hu x).trans ?_
    rw [mul_div_assoc',le_div_iff₀ htb,mul_comm (r^b)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hr hb) (norm_nonneg _)
  have hRe : 2 < R/e := (lt_div_iff₀ he).mpr hR
  have h₁ := hc hS hp hQ s hA (by positivity) ht.le hZ.clean hZ.moved hZ.priced hfall (R/e) hRe (by
    unfold t
    refine le_of_eq ?_
    field_simp)
  have hin : Z ∈ Clean (ball 0 (R/e)) := clean_mono (inner_unit_ball (by unfold unit; linarith only [hRe])) hZ.clean
  have h₂ := Priced.stretch hν hS hp hw hQ hU (by linarith only [hRe]) he hin h₁
  rw [mul_div_cancel₀ R he.ne'] at h₂
  have hmem : stretch Δ e Z ∈ Clean (ball 0 R) := by
    refine clean_mono (inner_unit_ball ?_) (clean_stretch he hZ.clean)
    have := mul_le_of_le_one_right he.le (show unit ≤ 1 by unfold unit; norm_num)
    linarith only [this,hR,he]
  refine (hf.bound hmem h₂).trans ?_
  rw [mul_assoc B]
  refine mul_le_mul_of_nonneg_left ?_ hf.nonneg
  have h₃ : (R/e)^b = ((e/R)^b)⁻¹ := by rw [← Real.inv_rpow (by positivity),inv_div]
  have h₄ : t^b = (e/R)^b * (32^b)⁻¹ := by
    rw [← Real.inv_rpow (by norm_num),← Real.mul_rpow (by positivity) (by norm_num)]
    congr 1
    unfold t
    field_simp
  have h₅ : 0 < (e/R)^b := by positivity
  have h₆ : (1:ℝ) ≤ 32^b := Real.one_le_rpow (by norm_num) hb
  have h₇ : C*(A + ‖x‖/t^b)/(R/e)^b = C*(A*(e/R)^b + 32^b*‖x‖) := by
    rw [h₃,h₄]
    field_simp
  rw [h₇,mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h₈ := mul_le_mul_of_nonneg_right h₆ (show 0 ≤ A*(e/R)^b by positivity)
  change A*(e/R)^b + 32^b*‖x‖ ≤ 32^b*(A*(e/R)^b + ‖x‖)
  linarith only [h₈]

/-- A table and an integral of tables. -/
theorem seen_integral (hν : IsFreeBoundaryState betaChi ν) (hb : 0 ≤ b) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 → Measured ν F p →
      Q ∈ clusterLaws ν F p → Scales Q Δ → System Q Δ → ∀ {R B : ℝ} {f : Table →ₗ[ℝ] ℝ}, Sees hν F p Q R B f →
        ∀ {e A : ℝ}, 0 < e → 2*e < R → 0 ≤ A → ∀ {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
          {Z₀ : Table} {Z : Θ → Table}, Tame hν F p Q Δ A Z₀ → (∀ q, Tame hν F p Q Δ A (Z q)) →
            Integrable (fun q => f (stretch Δ e (Z q))) μ →
            Integrable (fun q => Table.state (normalizedKernel Q) Δ (Z q)) μ →
            |f (stretch Δ e Z₀) + ∫ q, f (stretch Δ e (Z q)) ∂μ| ≤ B*C*((1 + μ.real Set.univ)*A*(e/R)^b +
              ‖Table.state (normalizedKernel Q) Δ Z₀ + ∫ q, Table.state (normalizedKernel Q) Δ (Z q) ∂μ‖) := by
  obtain ⟨C,hC,hc⟩ := seen hν hb
  refine ⟨C,hC,?_⟩
  intro F p Q Δ hS hp hw hQ hs s R B f hf e A he hR hA Θ _ μ _ Z₀ Z hZ₀ hZ hi hi'
  let g (Y : Table) : ℝ × space Q Δ := (f (stretch Δ e Y),Table.state (normalizedKernel Q) Δ Y)
  let V : Set (ℝ × space Q Δ) := g '' {Y | Tame hν F p Q Δ A Y}
  have hconv : Convex ℝ V := by
    rintro _ ⟨Y,hY,rfl⟩ _ ⟨Y',hY',rfl⟩ a c ha hc hac
    refine ⟨a • Y + c • Y',hY.combine hY' ha hc hac,?_⟩
    simp only [g,map_add,map_smul,Prod.smul_mk,Prod.mk_add_mk]
  have hbound : ∀ y ∈ closure V, |y.1| ≤ B*C*(A*(e/R)^b + ‖y.2‖) := by
    have hclosed : IsClosed {y : ℝ × space Q Δ | |y.1| ≤ B*C*(A*(e/R)^b + ‖y.2‖)} :=
      isClosed_le (by fun_prop) (by fun_prop)
    refine fun y hy => closure_minimal ?_ hclosed hy
    rintro _ ⟨Y,hY,rfl⟩
    exact hc hS hp hw hQ hs s hf he hR hA hY
  let m := μ.real Set.univ
  have hm : 0 ≤ m := measureReal_nonneg
  let y : ℝ × space Q Δ := (∫ q, f (stretch Δ e (Z q)) ∂μ,∫ q, Table.state (normalizedKernel Q) Δ (Z q) ∂μ)
  have hint : Integrable (fun q => g (Z q)) μ := hi.prodMk hi'
  have hy : ∫ q, g (Z q) ∂μ = y := integral_pair hi hi'
  have hmem : (1+m)⁻¹ • (g Z₀ + y) ∈ closure V := by
    have h₀ : g Z₀ ∈ closure V := subset_closure ⟨Z₀,hZ₀,rfl⟩
    by_cases hμ : μ = 0
    · have h₁ : m = 0 := by simp [m,hμ]
      have h₂ : y = 0 := by rw [← hy,hμ,integral_zero_measure]
      rw [h₁,h₂,add_zero,add_zero,inv_one,one_smul]
      exact h₀
    · have : NeZero μ := ⟨hμ⟩
      have hm₀ : 0 < m := by
        have h₁ : 0 < μ Set.univ := Measure.measure_univ_pos.mpr hμ
        exact ENNReal.toReal_pos h₁.ne' (measure_ne_top _ _)
      have h₁ : m⁻¹ • y ∈ closure V := by
        have h₂ := hconv.closure.average_mem isClosed_closure
          (.of_forall fun q => subset_closure ⟨Z q,hZ q,rfl⟩) hint
        rwa [average_eq,hy] at h₂
      have h₂ := hconv.closure h₀ h₁ (a := (1+m)⁻¹) (b := (1+m)⁻¹*m) (by positivity) (by positivity) (by field_simp)
      rwa [smul_smul,mul_assoc,mul_inv_cancel₀ hm₀.ne',mul_one,← smul_add] at h₂
  have h₁ := hbound _ hmem
  have h₂ : ((1+m)⁻¹ • (g Z₀ + y)).1 = (1+m)⁻¹*(f (stretch Δ e Z₀) + ∫ q, f (stretch Δ e (Z q)) ∂μ) := rfl
  have h₃ : ((1+m)⁻¹ • (g Z₀ + y)).2 = (1+m)⁻¹ • (Table.state (normalizedKernel Q) Δ Z₀ +
      ∫ q, Table.state (normalizedKernel Q) Δ (Z q) ∂μ) := rfl
  have hp₁ : 0 < 1+m := by positivity
  rw [h₂,h₃,abs_mul,norm_smul,abs_of_pos (inv_pos.mpr hp₁),Real.norm_of_nonneg (inv_pos.mpr hp₁).le,
    inv_mul_le_iff₀ hp₁] at h₁
  refine h₁.trans (le_of_eq ?_)
  change _ = B*C*((1+m)*A*(e/R)^b + _)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
