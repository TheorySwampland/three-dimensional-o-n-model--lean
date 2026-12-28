module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Clipped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Triangle

/-!
# Uniform second moments for the first magnetic fit

Clip the wall current first. A noisy exterior measurement then provides
a polynomial fit at any fixed tolerance, with a degree bound depending
on this tolerance. Its second moment has a bound independent of it.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open Displacement.Report (SingleBox wall support mirror_wall)
open Displacement.Odd (bounded_pow)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Y Z : Observable} {r h d : ℕ} {ε B D : ℝ}

theorem boundedL2 (hX : IsBoundedObservable X) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    MemLp X 2 ν.toMeasure := by
  obtain ⟨C,hC⟩ := hX.2
  exact MemLp.of_bound hX.1.aestronglyMeasurable C
    (.of_forall fun σ => (Real.norm_eq_abs (X σ)).le.trans (hC σ))

theorem mirror_chain (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z)
    (hx : DependsOn X (box r : Set Site)) (hy : DependsOn Y (box r : Set Site))
    (hz : DependsOn Z (box r : Set Site)) (hr : r ≤ h) :
    Shell.mirror ν (X - Z) h ≤ Shell.mirror ν (X - Y) h + Shell.mirror ν (Y - Z) h := by
  rw [show X - Z = X - Y + (Y - Z) by abel]
  exact Shell.mirror_add_le hν (hX.sub hY).1 (boundedL2 (hX.sub hY) _)
    (fun _ _ e => congrArg₂ (· - ·) (hx e) (hy e))
    (hY.sub hZ).1 (boundedL2 (hY.sub hZ) _)
    (fun _ _ e => congrArg₂ (· - ·) (hy e) (hz e)) hr

theorem mirror_L2 (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (he : 0 ≤ ε) (hs : (∫ σ, |X σ|^2 ∂ν.toMeasure) ≤ ε^2) (h : ℕ) :
    Shell.mirror ν X h ≤ ε := by
  let Y : Observable := fun σ => X (σ ∘ axisReflection 2 (2*h))
  have hY : IsBoundedObservable Y := Shell.flip_bounded hX _ _
  have hi₁ := (bounded_pow hX 2).integrable ν
  have hi₂ := (bounded_pow hY 2).integrable ν
  have hit : (∫ σ, |Y σ|^2 ∂ν.toMeasure) = ∫ σ, |X σ|^2 ∂ν.toMeasure :=
    Shell.integral_flip (X := fun σ => |X σ|^2) hν _ _ (bounded_pow hX 2).1
  have hh := integral_mono (((hX.mul hY).integrable ν).const_mul 2)
    (hi₁.add hi₂) (fun σ => by
      change 2 * (X σ * Y σ) ≤ |X σ|^2 + |Y σ|^2
      rw [sq_abs,sq_abs]
      linarith only [sq_nonneg (X σ - Y σ)])
  rw [integral_const_mul, integral_add' hi₁ hi₂] at hh
  change 2 * (∫ σ, X σ * Y σ ∂ν.toMeasure) ≤
    (∫ σ, |X σ|^2 ∂ν.toMeasure) + (∫ σ, |Y σ|^2 ∂ν.toMeasure) at hh
  rw [Shell.mirror, Real.sqrt_le_iff]
  refine ⟨he,?_⟩
  change (∫ σ, X σ * Y σ ∂ν.toMeasure) ≤ ε^2
  linarith only [hh,hit,hs]

theorem mirror_remove_wall (hν : IsFreeBoundaryState betaChi ν)
    (hY : IsBoundedObservable Y) (hy : DependsOn Y (box r : Set Site))
    (hr : 0 < r) (hrh : r ≤ h) : Shell.mirror ν (Y - wall r Y) h = 0 := by
  have hw : IsBoundedObservable (wall r Y) := hY.gibbsAverage _
  have hs := support hY.1 hr hy
  have ht : wall r (wall r Y) = wall r Y :=
    gibbsAverage_tower (Finset.Subset.refl _) hY
  have he : wall r (Y - wall r Y) = 0 := by
    simpa only [one_smul, ht, sub_self] using Approximation.linearity hY hw r 1
  rw [← mirror_wall hν (hY.sub hw) (fun _ _ e => congrArg₂ (· - ·) (hy e) (hs e)) hr hrh,
    he]
  simp [Shell.mirror]

theorem scaled_fit (hν : IsFreeBoundaryState betaChi ν) (hs : SingleBox ν)
    (hD : 0 < D) (hε : 0 < ε) :
    ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ Y : Observable,
      IsBoundedObservable Y → DependsOn Y (box (6*r) : Set Site) → (∀ σ, |Y σ| ≤ D) →
      ∃ P : Poly r, P.Bound ν d C ∧
        (∫ σ, |wall (12*r) Y σ - P.eval σ|^2 ∂ν.toMeasure) ≤ ε^2 := by
  obtain ⟨d,hd⟩ := Approximation.unit_fit hν hs (div_pos hε hD)
  refine ⟨d,1 + d + |D| * d,by positivity,?_⟩
  filter_upwards [hd] with r hr Y hY hy hb
  have hv : ∀ σ, |(D⁻¹ • Y) σ| ≤ 1 := by
    intro σ
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hD),
      inv_mul_le_iff₀ hD, mul_one]
    exact hb σ
  obtain ⟨P,hP,hfit⟩ := hr _ (hY.smul _).1
    (fun _ _ e => congrArg (D⁻¹ * ·) (hy e)) hv
  refine ⟨Approximation.scale D P,Approximation.bound_scale D hP,?_⟩
  have he : wall (12*r) Y = D • wall (12*r) (D⁻¹ • Y) := by
    funext σ
    simp only [wall, gibbsAverage, Pi.smul_apply, smul_eq_mul, integral_const_mul,
      mul_inv_cancel_left₀ hD.ne']
  rw [Approximation.eval_scale, he]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, sq_abs, mul_pow, integral_const_mul]
  simp only [sq_abs] at hfit
  exact (mul_le_mul_of_nonneg_left hfit (sq_nonneg D)).trans_eq (by field_simp)

theorem fit_second (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (he : (∫ σ, |X σ - Y σ|^2 ∂ν.toMeasure) ≤ ε^2)
    (hε : 0 ≤ ε) (he' : ε ≤ 1)
    (hb : (∫ σ, |X σ|^2 ∂ν.toMeasure) ≤ B) :
    (∫ σ, |Y σ|^2 ∂ν.toMeasure) ≤ 2*B + 2 := by
  have h₀ : IsBoundedObservable (0:Observable) := .of_continuous continuous_const
  have hh := Approximation.chain ν h₀ hX hY
  simp only [Pi.zero_apply, zero_sub, abs_neg] at hh
  linarith only [he, hh, hb, pow_le_pow_left₀ hε he' 2]

def Prepared (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 3,
      ∃ P : Poly r, P.Bound ν d C ∧ P.OddBoth ∧
        (∫ σ, |P.eval σ|^2 ∂ν.toMeasure) ≤ B ∧ ∀ h : ℕ, 128*r ≤ h →
          Shell.mirror ν (Flow.J r i - P.eval) h ≤ ε

theorem prepare (hν : IsFreeBoundaryState betaChi ν) (hc : Screen.Flow.Clipped ν)
    (hs : SingleBox ν) : Prepared ν := by
  obtain ⟨B, hB, _, hb⟩ := hc
  refine ⟨2*B+2, by positivity, ?_⟩
  intro ε hε
  let e := min 1 (ε/2)
  have he : 0 < e := lt_min one_pos (half_pos hε)
  obtain ⟨D,hD,hd⟩ := hb e he
  obtain ⟨d,C,hC,hfit⟩ := scaled_fit hν hs hD he
  refine ⟨d,C,hC,?_⟩
  filter_upwards [hd,hfit,eventually_gt_atTop 0] with r hr hfit' hr' i
  obtain ⟨Y,hY,hy,hy',hy₂,hj⟩ := hr i
  obtain ⟨P,hP,herr⟩ := hfit' Y hY hy hy'
  obtain ⟨Q,hQ,hodd,hq,hq'⟩ := hP.parity hν
  have hw : IsBoundedObservable (wall (12*r) Y) := hY.gibbsAverage _
  have hp := IsBoundedObservable.of_continuous P.continuous
  have h₂ := (Approximation.contraction hν hY (12*r)).trans hy₂
  refine ⟨Q,hQ,hodd,hq.trans (fit_second ν hw hp herr he.le (min_le_left ..) h₂),?_⟩
  intro t ht
  have h₁₂ : DependsOn Y (box (12*r) : Set Site) :=
    hy.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))
  have hs' := support hY.1 (by omega : 0 < 12*r) h₁₂
  have h₁₈ : DependsOn Y (box (18*r) : Set Site) :=
    hy.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))
  refine (hq' i t ht).trans ((mirror_chain hν (.of_continuous (Flow.J_continuous r i))
    hY hp ((Flow.J_dependsOn r i).mono (Finset.coe_subset.mpr
      (Critical.Cut.box_subset (by omega)))) h₁₈ P.depends (by omega)).trans ?_)
  have hv := mirror_chain hν hY hw hp h₁₈
    (hs'.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))))
    P.depends (by omega : 18*r ≤ t)
  rw [mirror_remove_wall hν hY h₁₂ (by omega) (by omega), zero_add] at hv
  have hh := hv.trans (mirror_L2 hν (hw.sub hp) he.le herr t)
  linarith only [hj t ht, hh, show e ≤ ε/2 from min_le_right _ _]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
