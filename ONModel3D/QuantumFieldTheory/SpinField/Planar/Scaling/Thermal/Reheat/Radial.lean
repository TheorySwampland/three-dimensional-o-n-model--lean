module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Orthogonal
import NonzeroQFT.EuclideanCutoff
import Mathlib.Tactic.FieldSimp

/-! Rotational invariance of the heated point kernel in the original
probe normalization. A single change of length and amplitude identifies
all displacements with point readings on one dyadic window limit.
No division by a limiting covariance is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open QFTInfra.Foundation
open Stress (position)
open Decay.Flat (mesh mesh_val)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

variable {D : ℝ}

private theorem dyadic_position {n : ℕ} (hn : 0 < n) (x : Site) :
    magnification n • position (reciprocal n hn) x = position (mesh (Nat.log 2 n)) x := by
  have h₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, position, magnification, reciprocal, mesh_val]
  field_simp

/-- The interval of temperatures in each tail is fixed before
extracting the common dyadic subsequence. -/
theorem kernel_window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop)
    (hq : 0 ≤ q) (hm : ∀ᶠ i in atTop, rate betaChi T m (u i) q ≤ D) :
    ∃ (W : FieldLaw 2) (a d : ℝ), Length.InWindow D W ∧ 0 < a ∧ 0 ≤ d ∧
      ∀ X : Point 2, X ≠ 0 → kernel P X = d * kernel W (a • X) := by
  have hu := h.strict.tendsto_atTop
  have hb := eventually_band hT hq hu
  obtain ⟨C, hc⟩ := dyadic_compare hν hS hp h.pos hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.and (hm.and hc))
  let v (j : ℕ) := j + N
  have hv : StrictMono v := strictMono_id.add_const N
  have hg (i : ℕ) := hN (v i) (Nat.le_add_left _ _)
  let b (i : ℕ) : Length.Band := ⟨temperature betaChi T (u (v i)) q, (hg i).1⟩
  let j (i : ℕ) := Nat.log 2 (u (v i))
  have hj : Tendsto j atTop atTop := tendsto_log_two.comp (hu.comp hv.tendsto_atTop)
  have hcut (i) : (2 : ℝ)^(j i) * m (b i) ≤ D :=
    Length.dyadic_window (Length.in_band (b i).property) (h.pos (v i)) (hg i).2.1
  let z (i : ℕ) := (probeUnit ν S p (reciprocal (u i) (h.pos i))).val ^ 2
  let f (i : ℕ) := (magnification (u (v i)), z (v i) / dyadicWeight (b i) (u (v i)))
  have hf (i : ℕ) : f i ∈ Set.Icc 1 2 ×ˢ Set.Icc 0 C :=
    ⟨magnification_mem (h.pos _), (hg i).2.2 (b i)⟩
  obtain ⟨⟨a,d⟩, had, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hf
  have ha : 0 < a := zero_lt_one.trans_le had.1.1
  obtain ⟨k, W, hk, hl⟩ := Length.extract (b ∘ φ) (j ∘ φ)
  let ψ := φ ∘ k
  have hψ := hφ.comp hk
  have hθ := (hv.comp hψ).tendsto_atTop
  have hj' : Tendsto (j ∘ ψ) atTop atTop := hj.comp hψ.tendsto_atTop
  have hw : Length.InWindow D W := ⟨b ∘ ψ, j ∘ ψ, hj', fun i => hcut _, hl⟩
  have hm' : Tendsto (fun i => magnification (u (v (ψ i)))) atTop (𝓝 a) :=
    hlim.fst_nhds.comp hk.tendsto_atTop
  have hd : Tendsto (fun i => z (v (ψ i)) / dyadicWeight (b (ψ i)) (u (v (ψ i))))
      atTop (𝓝 d) := hlim.snd_nhds.comp hk.tendsto_atTop
  refine ⟨W, a, d, hw, ha, had.2.1, fun X hX => ?_⟩
  let A i := reciprocal (u i) (h.pos i)
  let x i := translationSite (A i).val X
  have hv' := vanishing_reciprocal h.strict h.pos
  have hx : Tendsto (fun i => position (A i) (x i)) atTop (𝓝 X) := by
    apply tendsto_sub_nhds_zero_iff.mp
    exact squeeze_zero_norm (fun i => norm_latticePoint_translationSite_sub_le (A i).property X) hv'
  have hlP := tendsto_kernel hν hS hp hv' (hb.mono fun _ hi => Length.in_band hi) h.heated hX hx
  have hx' : Tendsto (fun i => position (mesh (j (ψ i))) (x (v (ψ i)))) atTop (𝓝 (a • X)) :=
    (hm'.smul (hx.comp hθ)).congr fun _ => dyadic_position (h.pos _) _
  have hlW := Length.point_limit (b := b ∘ ψ) hj' hl
    (smul_ne_zero ha.ne' hX) (x := x ∘ v ∘ ψ) hx'
  refine tendsto_nhds_unique_of_eventuallyEq (hlP.comp hθ) (hd.mul hlW)
    (Eventually.of_forall fun i => ?_)
  let n := v (ψ i)
  change z n * spinTwoPoint (XY.freeState (b (ψ i))) (x n) =
    z n / dyadicWeight (b (ψ i)) (u n) * (dyadicWeight (b (ψ i)) (u n) *
      spinTwoPoint (XY.freeState (b (ψ i))) (x n))
  rw [← mul_assoc, div_mul_cancel₀ _ (dyadicWeight_pos _ _).ne']

theorem kernel_radial_of_bounded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop)
    (hq : 0 ≤ q) (hm : ∀ᶠ i in atTop, rate betaChi T m (u i) q ≤ D) :
    ∀ X : Point 2, X ≠ 0 → kernel P X = profile P (Critical.Interaction.radius X) := by
  obtain ⟨W, a, d, hw, ha, _, he⟩ := kernel_window hν hS hp h hT hq hm
  intro X hX
  let r := Critical.Interaction.radius X
  have hr : 0 < r := Stress.Geometry.radius_pos hX
  have hn : (Pi.single 0 r : Point 2) ≠ 0 := fun h₀ =>
    hr.ne' (by simpa using congrFun h₀ 0)
  change kernel P X = kernel P (Pi.single 0 r)
  rw [he X hX, he _ hn]
  refine congrArg (d * ·) (hw.kernel_eq ?_)
  have hr' : Critical.Interaction.radius (Pi.single 0 r : Point 2) = r := by
    simp [Critical.Interaction.radius, Pi.single_apply, Real.sqrt_sq hr.le]
  rw [Stress.Geometry.interaction_radius, Stress.Geometry.interaction_radius,
    Stress.Geometry.radius_smul ha.le, Stress.Geometry.radius_smul ha.le]
  exact congrArg (a * ·) hr'.symm

theorem kernel_radial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0)) :
    ∀ X : Point 2, X ≠ 0 → kernel P X = profile P (Critical.Interaction.radius X) :=
  kernel_radial_of_bounded hν hS hp h hT hq (hz.eventually_le_const zero_lt_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
