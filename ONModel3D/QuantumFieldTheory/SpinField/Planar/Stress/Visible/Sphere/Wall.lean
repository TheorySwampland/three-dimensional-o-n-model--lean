module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! One local reading at the origin and its reflection in a moving plane.
The two centers are far enough apart to pay one prediction factor
for each copy, independently of the microscopic sup norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal IsLocalL2)

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {c : Part} {n : ℕ → ℕ} {Z : Gap.Local c n} {m : ℕ}
    {ι : Type} [Fintype ι] {X : Observable} {t : ℤ}

variable {r : ℕ} {C : ℝ}

def twin (t : ℤ) : Fin 2 → Site := ![0, t • (Normal.axis 0).v]

theorem apart_twin (h : 16 * (r : ℤ) < t) : Apart (twin t) r := by
  have ht : 0 < t := by omega
  have hd : 16 * (r : ℝ) < dist (t • (Normal.axis 0).v) 0 := by
    rw [Normal.dist_zsmul_v, abs_of_pos (by exact_mod_cast ht : 0 < (t : ℝ))]
    exact_mod_cast h
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rw [dist_comm]
    exact hd
  · exact hd
  · exact (hij rfl).elim

theorem below_of_box (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site))
    (h : 16 * (r : ℤ) < t) : Below t X := by
  refine ⟨hX, box r, (box r).finite_toSet, ?_, hs⟩
  intro x hx
  have h₀ := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)).2
  change 2 * x 0 ≤ t
  omega

theorem mirrorSquare_wall (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hw : WallBound ν (twin t) r C) (hd : Apart (twin t) r)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) :
    mirrorSquare ν t X ≤ C * prediction X r ^ 2 := by
  let m := Normal.axis 0
  let F : Fin 2 → Observable := ![X, fun σ => X (σ ∘ m.mirror 0)]
  have hF (i : Fin 2) : IsBoundedObservable (F i) := by
    fin_cases i
    · exact hX
    · exact hX.reindex _
  have hS (i : Fin 2) : DependsOn (F i) (box r : Set Site) := by
    fin_cases i
    · exact hs
    intro σ τ he
    refine hs fun u hu => he (m.mirror 0 u) ?_
    have h := (m.mirror_isometry 0).dist_eq u 0
    rw [show m.mirror 0 0 = 0 by simp, dist_zero_right, dist_zero_right] at h
    exact mem_box_norm.mpr (h.trans_le (mem_box_norm.mp hu))
  have hh := hw.estimate hν hr hd hF hS
  have he (σ : SpinConfiguration 2) :
      boxWord (twin t) F σ = X σ * X (σ ∘ axisReflection 0 t) := by
    rw [boxWord, Fin.prod_univ_two]
    change X (QFTInfra.LatticeMaximalCorrelation.translate 0 σ) *
      X (QFTInfra.LatticeMaximalCorrelation.translate (t • m.v) σ ∘ m.mirror 0) = _
    have h₀ : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ :=
      funext fun u => by simp [QFTInfra.LatticeMaximalCorrelation.translate]
    have he' : QFTInfra.LatticeMaximalCorrelation.translate (t • m.v) σ ∘ m.mirror 0 =
        σ ∘ m.mirror t := by
      funext u
      rw [Function.comp_apply, QFTInfra.LatticeMaximalCorrelation.translate, Function.comp_apply,
        m.mirror_zero, m.mirror_eq]
    rw [h₀, he', ← Normal.axis_mirror]
  have hp : ∏ i, prediction (F i) r = prediction X r ^ 2 := by
    rw [Fin.prod_univ_two]
    change prediction X r * prediction (fun σ => X (σ ∘ m.mirror 0)) r = _
    rw [prediction_mirror, sq]
  simp only [he, hp] at hh
  exact (le_abs_self _).trans hh

theorem level_apart (hρ : 0 < ρ) (k : ℕ) (hr : 0 < ⌊ρ / 32 * k⌋₊) :
    16 * (⌊ρ / 32 * k⌋₊ : ℤ) < level ρ k := by
  have hf := Nat.floor_le (by positivity : 0 ≤ ρ / 32 * (k : ℝ))
  have hl : 32 * ⌊ρ / 32 * k⌋₊ ≤ ⌊ρ * k⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [hf]
  unfold level
  omega

/-- Bounds at each fixed physical radius follow by testing the original
degree estimate at the fraction ρ/32. -/
theorem degree_square (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) :
    ∃ A : ℝ, 0 < A ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ᶠ j in atTop,
      Below (level ρ (n j)) (Z.X j) ∧
        mirrorSquare ν (level ρ (n j)) (Z.X j) ≤ (A * ρ ^ (-p)) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := hw 2
  obtain ⟨D, hD, hh⟩ := hd
  refine ⟨Real.sqrt C * D * (1/32 : ℝ) ^ (-p), by positivity, ?_⟩
  intro ρ hρ hρ'
  have hu : 0 < ρ / 32 := by positivity
  have hg := Gap.fraction_grows hn hu
  filter_upwards [hg.eventually hc, hg.eventually (eventually_gt_atTop 0),
    Z.support_fraction hu, hh _ hu (by linarith)] with j hwall hr hs hpred
  have ht := level_apart hρ (n j) hr
  have hs' := dependsOn_box_mono hs (Z.support j)
  have ha := apart_twin ht
  refine ⟨below_of_box (Z.bounded j) hs' ht,
    (mirrorSquare_wall hν hr (hwall _ ha) ha (Z.bounded j) hs').trans ?_⟩
  have hp := prediction_nonneg (Z.X j) ⌊ρ / 32 * n j⌋₊
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpred 2) hC.le).trans_eq ?_
  rw [div_eq_mul_one_div ρ 32, Real.mul_rpow hρ.le (by norm_num)]
  simp only [mul_pow, Real.sq_sqrt hC.le]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
