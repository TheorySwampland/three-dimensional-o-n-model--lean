module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar

/-! The uncentered mirror seminorm and its covariance formula in the
free state of the temperature band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Displacement
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr)
open Shell (mirror mirror_nonneg)
open NonGaussian.Dipole

variable (b : Length.Band) {X Y : Observable} {r s : ℕ}

private theorem below {h : ℕ} (hr : r ≤ h) :
    (box r : Set Site) ⊆ {x | axis.ht x ≤ 2*(h:ℤ)} := by
  intro x hx
  have hc := (coord_le hx 2).2
  change axis.ht x ≤ 2*(h:ℤ)
  rw [axis,Normal.axis_ht]
  omega

theorem axis_mirror_eq (k : ℤ) : axis.mirror k =
    QFTInfra.Lattice.MaximalCorrelation.axisReflection 2 k :=
  (Normal.axis_mirror 2 k).trans rfl

theorem mirror_sq (hX : InBox (XY.freeState b) r X) (hr : r ≤ s) :
    mirror (XY.freeState b) X s ^ 2 =
      ∫ σ, X σ * X (σ ∘ axis.mirror (2*s)) ∂(XY.freeState b).toMeasure := by
  have hp := Reflection.scalar_nonneg (ν := XY.freeState b) (Length.input b).reflected axis
    (box r).finite_toSet (.inl (below hr)) hX
  simpa only [mirror,axis_mirror_eq] using Real.sq_sqrt hp

theorem square (hX : InBox (XY.freeState b) r X) (hr : r ≤ s) :
    mirror (XY.freeState b) X s ^ 2 = axis.reflectedCov (XY.freeState b).toMeasure (2*s) X +
      (∫ σ, X σ ∂(XY.freeState b).toMeasure)^2 := by
  rw [mirror_sq b hX hr,Reflection.mirror_integral (Length.input b).reflected axis _ hX.memLp]
  rfl

theorem move_inBox (hX : InBox (XY.freeState b) r X) {u : Site} (hu : u ∈ box s) :
    InBox (XY.freeState b) (r+s) (shift u X) := by
  apply (hX.shift_image (Length.input b).reflected u).mono
  rintro _ ⟨x,hx,rfl⟩
  change u+x ∈ box (r+s)
  rw [add_comm u x]
  exact add_mem hx hu

theorem difference_inBox (hX : InBox (XY.freeState b) r X) (i : Fin 3) :
    InBox (XY.freeState b) (r+1) (incr (step i) X) :=
  (move_inBox b hX (step_mem i)).sub (hX.enlarge (by omega))

theorem mirror_antitone (hX : InBox (XY.freeState b) r X) {h : ℕ}
    (hr : r ≤ h) (hs : h ≤ s) :
    mirror (XY.freeState b) X s ≤ mirror (XY.freeState b) X h := by
  apply le_of_sq_le_sq _ (mirror_nonneg ..)
  rw [square b hX (hr.trans hs),square b hX hr]
  exact add_le_add_left
    (axis.reflectedCov_antitone (Length.input b).reflected hX.slab (by omega) (by omega)) _

theorem shift_le (hX : InBox (XY.freeState b) r X) {h l : ℕ}
    (hr : r ≤ h) (hs : h+l ≤ s) {u : Site} (hu : u ∈ box l) :
    mirror (XY.freeState b) (shift u X) s ≤ mirror (XY.freeState b) X h := by
  have hmean : (∫ σ, shift u X σ ∂(XY.freeState b).toMeasure) =
      ∫ σ, X σ ∂(XY.freeState b).toMeasure :=
    Transfer.invariant ((Length.input b).reflected.stationary u) hX.measurable
  apply le_of_sq_le_sq _ (mirror_nonneg ..)
  rw [square b (move_inBox b hX hu) (by omega),square b hX hr,hmean,
    Normal.reflectedCov_shift axis (Length.input b).reflected _ _ hX.memLp]
  have := coord_le hu 2
  rw [axis,Normal.axis_ht]
  exact add_le_add_left
    (axis.reflectedCov_antitone (Length.input b).reflected hX.slab (by omega) (by omega)) _

set_option maxHeartbeats 450000 in
private theorem pair_le (hX : InBox (XY.freeState b) s X) (hY : InBox (XY.freeState b) s Y) :
    (∫ σ, X σ * Y (σ ∘ axis.mirror (2*s)) ∂(XY.freeState b).toMeasure) ≤
      mirror (XY.freeState b) X s * mirror (XY.freeState b) Y s := by
  let k : ℤ := 2*s
  have hr := Length.input b |>.reflected
  have hs : (box s : Set Site) ⊆ {x | axis.ht x ≤ k} := below le_rfl
  have hp := axis.mirror_preserving hr k
  have he (σ : SpinConfiguration 2) : (σ ∘ axis.mirror k) ∘ axis.mirror k = σ :=
    funext fun x => congrArg σ (axis.mirror_involutive k x)
  have hY' : QFTInfra.LatticeMaximalCorrelation.IsLocalL2 (XY.freeState b).toMeasure
      (axis.mirror k '' (box s : Set Site)) (fun σ => Y (σ ∘ axis.mirror k)) := hY.pullback hp
  have h := Reflection.scalar_sq_le (ν := XY.freeState b) (j := k) (k := k) hr axis (le_refl k)
    (box s).finite_toSet hs ((box s).finite_toSet.image _)
    (Reflection.mirror_maps axis hs).image_subset hX hY'
  refine le_of_sq_le_sq ?_ (mul_nonneg (mirror_nonneg ..) (mirror_nonneg ..))
  rw [mul_pow,mirror_sq b hX le_rfl,mirror_sq b hY le_rfl]
  have hdiag : (∫ σ, Y (σ ∘ axis.mirror k) * Y ((σ ∘ axis.mirror k) ∘ axis.mirror k)
      ∂(XY.freeState b).toMeasure) =
      ∫ σ, Y σ * Y (σ ∘ axis.mirror k) ∂(XY.freeState b).toMeasure :=
    integral_congr_ae (.of_forall fun σ => by
      simp only [he]
      exact mul_comm _ _)
  exact h.trans_eq (congrArg (fun u : ℝ =>
    (∫ σ, X σ * X (σ ∘ axis.mirror k) ∂(XY.freeState b).toMeasure) * u) hdiag)

theorem add_le (hX : InBox (XY.freeState b) s X) (hY : InBox (XY.freeState b) s Y) :
    mirror (XY.freeState b) (X+Y) s ≤ mirror (XY.freeState b) X s + mirror (XY.freeState b) Y s := by
  let μ := (XY.freeState b).toMeasure
  let θ := fun σ : SpinConfiguration 2 => σ ∘ axis.mirror (2*s)
  have hp : MeasurePreserving θ μ μ := axis.mirror_preserving (Length.input b).reflected _
  have hX' := hX.memLp.comp_measurePreserving hp
  have hY' := hY.memLp.comp_measurePreserving hp
  have hXX : Integrable (fun σ => X σ * X (θ σ)) μ := hX.memLp.integrable_mul hX'
  have hXY : Integrable (fun σ => X σ * Y (θ σ)) μ := hX.memLp.integrable_mul hY'
  have hYX : Integrable (fun σ => Y σ * X (θ σ)) μ := hY.memLp.integrable_mul hX'
  have hYY : Integrable (fun σ => Y σ * Y (θ σ)) μ := hY.memLp.integrable_mul hY'
  have h₁ := pair_le b hX hY
  have h₂ := pair_le b hY hX
  have he : (∫ σ, (X+Y) σ * (X+Y) (θ σ) ∂μ) =
      (∫ σ, X σ * X (θ σ) ∂μ) + (∫ σ, X σ * Y (θ σ) ∂μ) +
        (∫ σ, Y σ * X (θ σ) ∂μ) + (∫ σ, Y σ * Y (θ σ) ∂μ) := by
    erw [← integral_add hXX hXY,← integral_add (hXX.add hXY) hYX,
      ← integral_add ((hXX.add hXY).add hYX) hYY]
    exact integral_congr_ae (.of_forall fun σ => by simp only [Pi.add_apply]; ring)
  apply le_of_sq_le_sq _ (add_nonneg (mirror_nonneg ..) (mirror_nonneg ..))
  rw [add_sq,mirror_sq b (hX.add hY) le_rfl,mirror_sq b hX le_rfl,mirror_sq b hY le_rfl]
  change (∫ σ, (X+Y) σ * (X+Y) (θ σ) ∂μ) ≤ _
  rw [he]
  linarith only [h₁,h₂]

theorem sub_le (hX : InBox (XY.freeState b) s X) (hY : InBox (XY.freeState b) s Y) :
    mirror (XY.freeState b) (X-Y) s ≤ mirror (XY.freeState b) X s + mirror (XY.freeState b) Y s := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ Y]
  exact (add_le b hX (hY.smul (-1))).trans_eq (by rw [Shell.mirror_smul,abs_neg,abs_one,one_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
