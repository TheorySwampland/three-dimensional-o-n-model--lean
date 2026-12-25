module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Newton
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Loss
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Result
import NonGaussianQFT.GaussianMoment

/-! Along radii with vanishing one-step loss the four-point function of all
bounded charged windows tends to its Wick value, uniformly in the windows.
The deficit form of one smooth window dominates, large-charge/exponent.md and
summable/average.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint fourth_moment_eq_of_gaussianLaw)
open Deficit (windowField latticeField_window)
open Fourth (green form form_le)
open Tensor (IsWick)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The deficit form of one smooth window in units of the field limit. -/
theorem form_field (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (i j : Fin N) (φ : RealTest) (n : ℕ)
    {S : Finset Site} (hS : ∀ x ∉ S, φ (latticePoint (((2^n : ℕ) : ℝ)⁻¹) x) = 0) :
    let W := window S fun x => φ (latticePoint (((2^n : ℕ) : ℝ)⁻¹) x)
    let E (b : SpinSpace N) (p : ℕ) := ∫ σ, latticeField (varianceUnit ν hg) (mesh n) σ
      (OrderedPhase.directionTest b φ) ^ p ∂ν.toMeasure
    let ei : SpinSpace N := EuclideanSpace.single i 1
    let ej : SpinSpace N := EuclideanSpace.single j 1
    Critical.amplitude ν (2^n)^4 * form i j ν W W W W =
      E ei 2 ^ 2 - (E (ei+ej) 4 + E (ei-ej) 4 - 2 * E ei 4 - 2 * E ej 4) / 12 := by
  intro W E ei ej
  let A := Critical.amplitude ν (2^n)
  let U (k : Fin N) := Fourth.field k W
  have hU (k : Fin N) (σ : SpinConfiguration N) : windowField φ k (2^n) σ = U k σ := by
    simp only [U, W]
    rw [field_window, windowField, tsum_eq_sum fun x hx => by rw [hS x hx, zero_mul]]
  have hUc (k : Fin N) : Continuous (U k) := Fourth.continuous_field k W
  have hf (k : Fin N) (σ : SpinConfiguration N) :
      latticeField (varianceUnit ν hg) (mesh n) σ
        (OrderedPhase.directionTest (EuclideanSpace.single k 1) φ) = A * U k σ := by
    rw [← hU]
    exact latticeField_window hg φ n σ
  have hadd (σ : SpinConfiguration N) : latticeField (varianceUnit ν hg) (mesh n) σ
      (OrderedPhase.directionTest (ei+ej) φ) = A * U i σ + A * U j σ := by
    rw [← hf i, ← hf j, ← map_add]
    congr 1
    ext x : 1
    simp only [add_apply, OrderedPhase.directionTest_apply, smul_add, ei, ej]
  have hsub (σ : SpinConfiguration N) : latticeField (varianceUnit ν hg) (mesh n) σ
      (OrderedPhase.directionTest (ei-ej) φ) = A * U i σ - A * U j σ := by
    rw [← hf i, ← hf j, ← map_sub]
    congr 1
    ext x : 1
    simp only [sub_apply, OrderedPhase.directionTest_apply, smul_sub, ei, ej]
  have hc : form i j ν W W W W = Fourth.cross i j ν W W W W := by rw [form]; ring
  have h2 : E ei 2 = A^2 * green i ν W W := by
    simp only [E, ei, hf, green, mul_pow, integral_const_mul]
    congr 1
    exact integral_congr_ae (.of_forall fun σ => sq _)
  have h4 : (E (ei+ej) 4 + E (ei-ej) 4 - 2 * E ei 4 - 2 * E ej 4) / 12 =
      A^4 * ∫ σ, U i σ * U i σ * (U j σ * U j σ) ∂ν.toMeasure := by
    simp only [E, hadd, hsub]
    simp only [ei, ej, hf]
    have i1 : Integrable (fun σ => (A * U i σ + A * U j σ)^4) ν.toMeasure :=
      Fourth.integrable ((((hUc i).const_mul A).add ((hUc j).const_mul A)).pow 4)
    have i2 : Integrable (fun σ => (A * U i σ - A * U j σ)^4) ν.toMeasure :=
      Fourth.integrable ((((hUc i).const_mul A).sub ((hUc j).const_mul A)).pow 4)
    have i3 (k : Fin N) : Integrable (fun σ => -2 * (A * U k σ)^4) ν.toMeasure :=
      Fourth.integrable ((((hUc k).const_mul A).pow 4).const_mul (-2))
    have h5 := integral_four i1 i2 (i3 i) (i3 j)
    simp only [integral_const_mul (-2:ℝ)] at h5
    have h6 : (∫ σ, (A * U i σ + A * U j σ)^4 + (A * U i σ - A * U j σ)^4 + -2 * (A * U i σ)^4 +
        -2 * (A * U j σ)^4 ∂ν.toMeasure) =
        12 * (A^4 * ∫ σ, U i σ * U i σ * (U j σ * U j σ) ∂ν.toMeasure) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun σ => by ring)
    rw [h6] at h5
    linarith
  rw [hc, h2, h4, Fourth.cross]
  change A^4 * _ = _
  simp only [U]
  ring

theorem wick_of_flat (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {m : ℕ → ℕ} (hm : StrictMono m)
    (hf : Tendsto (fun n => loss (fun x => (h.point x).1) (m n + 1) -
      loss (fun x => (h.point x).1) (m n)) atTop (𝓝 0)) :
    IsWick i j ν (fun n => 2^(m n)) := by
  obtain ⟨hi,h₀,hX⟩ := boundary_input hN h
  have hg := hi.positive.twoPoint_nonneg
  have hNp : (0:ℝ) < N := by exact_mod_cast N.pos
  intro L ε hε
  by_contra hne
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hne)
  obtain ⟨k,μ,S,hk,hl,hs,ho,hd⟩ := exists_limit hi (hm.comp hφ)
  let l (n : ℕ) : ℕ := m (φ (k n))
  have hmono : StrictMono l := hm.comp (hφ.comp hk)
  obtain ⟨hG,c,hc,hn⟩ := flat_limit hi h₀ hX hmono (hf.comp (hφ.comp hk).tendsto_atTop) hl hs ho hd
  have hr : (0:ℝ) < L + 1 := by positivity
  let χ := spot 0 hr
  have hχ := spot_compact 0 hr
  let q := c * newtonPair χ χ
  have hF := isLatticeField (N := N) (varianceUnit ν hg)
  have hm2 (b : SpinSpace N) :
      (∫ ω, ω (OrderedPhase.directionTest b χ) ^ 2 ∂μ.toMeasure) = ‖b‖^2 * q := by
    rw [← hn b χ χ hχ hχ]
    exact integral_congr_ae (.of_forall fun ω => sq _)
  have hm4 (b : SpinSpace N) :
      (∫ ω, ω (OrderedPhase.directionTest b χ) ^ 4 ∂μ.toMeasure) = 3 * (‖b‖^2 * q)^2 := by
    have hx : Measurable (fun ω : QuantumFieldTheory.SpinField.Field N =>
      ω (OrderedPhase.directionTest b χ)) := (continuous_eval_const _).measurable
    rw [← hm2]
    exact fourth_moment_eq_of_gaussianLaw ⟨hx.aemeasurable, IsGaussian.eq_gaussianReal _ (hG _)⟩
      (hd.1 _)
  let E (b : SpinSpace N) (p n : ℕ) := ∫ σ, latticeField (varianceUnit ν hg) (mesh (l n)) σ
    (OrderedPhase.directionTest b χ) ^ p ∂ν.toMeasure
  have hE2 (b : SpinSpace N) : Tendsto (E b 2) atTop (𝓝 (‖b‖^2 * q)) := by
    rw [← hm2]
    exact hF.power_tendsto hl _ 2
  have hE4 (b : SpinSpace N) : Tendsto (E b 4) atTop (𝓝 (3 * (‖b‖^2 * q)^2)) := by
    rw [← hm4]
    exact hF.power_tendsto hl _ 4
  let ei : SpinSpace N := EuclideanSpace.single i 1
  let ej : SpinSpace N := EuclideanSpace.single j 1
  have h1 (k : Fin N) : ‖(EuclideanSpace.single k 1 : SpinSpace N)‖ = 1 := by simp
  have horth : inner ℝ ei ej = 0 := by
    simp [ei, ej, EuclideanSpace.inner_single_left, hij]
  have hplus : ‖ei+ej‖^2 = 2 := by
    rw [norm_add_sq_real, horth, h1, h1]
    norm_num
  have hminus : ‖ei-ej‖^2 = 2 := by
    rw [norm_sub_sq_real, horth, h1, h1]
    norm_num
  have hlim : Tendsto (fun n => E ei 2 n ^ 2 - (E (ei+ej) 4 n + E (ei-ej) 4 n - 2 * E ei 4 n -
      2 * E ej 4 n) / 12) atTop (𝓝 0) := by
    have := ((hE2 ei).pow 2).sub ((((hE4 (ei+ej)).add (hE4 (ei-ej))).sub
      ((hE4 ei).const_mul 2)).sub ((hE4 ej).const_mul 2) |>.div_const 12)
    refine this.congr' .rfl |>.trans_eq ?_
    rw [hplus, hminus, h1, h1]
    congr 1
    ring
  have he0 : (Pi.single 0 1 : Point 2) ≠ 0 := by simp
  have hax := (point_limit hi hmono.tendsto_atTop hl hn he0 (x := fun n => axis (2^(l n)))
    (by simp only [latticePoint_axis]; exact tendsto_const_nhds)).const_mul (2 / (N:ℝ))
  have hv : newtonValue (Pi.single 0 1) = (4 * Real.pi)⁻¹ := by
    simp [newtonValue, Pi.single_apply]
  have hπ := Real.pi_pos
  have hτ : 0 < 2 / (N:ℝ) * (N * (c * newtonValue (Pi.single 0 1))) := by rw [hv]; positivity
  have hright := ((hax.pow 2).const_mul ε)
  have hleft := hlim.const_mul 8
  rw [mul_zero] at hleft
  obtain ⟨n,hn1⟩ := (hleft.eventually_lt hright (by positivity)).exists
  refine hbad (k n) fun f g a b lf lg la lb => ?_
  have hXn := susceptibility_pos hg (2^(l n))
  have hR : (0:ℝ) < ((2^(l n) : ℕ) : ℝ) := by positivity
  obtain ⟨T,hT⟩ := finite_sample hχ (inv_pos.mpr hR)
  let W := window T fun x => χ (latticePoint (((2^(l n) : ℕ) : ℝ)⁻¹) x)
  have hW0 (x : Site) : W x = χ (latticePoint (((2^(l n) : ℕ) : ℝ)⁻¹) x) := by
    simp only [W, window_apply]
    split_ifs with hx
    · rfl
    · exact (hT x hx).symm
  have hdom {u : Site → ℝ} (hu : ∀ x, |u x| ≤ 1) (x : Site) :
      |window (box (L * 2^(l n))) u x| ≤ 1 * W x := by
    rw [one_mul, hW0, window_apply]
    split_ifs with hx
    · refine (hu x).trans_eq ?_
      simp only [χ]
      rw [spot, OrderedPhase.Flat.scaledWindow_apply, sub_zero, plateau_one]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, norm_latticePoint (by positivity),
        inv_mul_le_iff₀ hr, inv_mul_le_iff₀ hR]
      have hx2 : dist x 0 ≤ (L * 2^(l n) : ℕ) := by
        rw [dist_pi_le_iff (by positivity)]
        intro s
        have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx s)
        rw [Int.dist_eq, Pi.zero_apply, Int.cast_zero, sub_zero, abs_le]
        exact_mod_cast this
      refine hx2.trans ?_
      push_cast
      nlinarith [pow_pos (two_pos : (0:ℝ) < 2) (l n)]
    · rw [abs_zero]
      exact spot_nonneg 0 hr _
  have hle := form_le hi.symmetric (fun f _ _ hh hk => Fourth.Cone.positive hij h f hh hk) zero_le_one zero_le_one zero_le_one zero_le_one
    (hdom lf) (hdom lg) (hdom la) (hdom lb)
  simp only [one_mul] at hle
  have hfield := form_field (ν := ν) hg i j χ (l n) hT
  change 8 * (E ei 2 n ^ 2 - (E (ei+ej) 4 n + E (ei-ej) 4 n - 2 * E ei 4 n -
    2 * E ej 4 n) / 12) < _ at hn1
  change Critical.amplitude ν (2^(l n))^4 * form i j ν W W W W = E ei 2 n ^ 2 -
    (E (ei+ej) 4 n + E (ei-ej) 4 n - 2 * E ei 4 n - 2 * E ej 4 n) / 12 at hfield
  rw [← hfield] at hn1
  have hA := amplitude_sq_mul hg (ν := ν) (n := 2^(l n)) (by positivity)
  rw [cumulant_sum hij h.stationary h.isotropic, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 8)]
  refine (mul_le_mul_of_nonneg_left hle (by norm_num)).trans ?_
  have hAx : (((2^(l n) : ℕ) : ℝ)^6 * axial i j ν (2^(l n))) =
      2 / (N:ℝ) * (spinTwoPoint ν (axis (2^(l n))) / density ν (2^(l n))) *
        (((2^(l n) : ℕ) : ℝ)^3 * susceptibility ν (2^(l n))) := by
    rw [axial, Growth.charge_one h.stationary h.isotropic, density]
    field_simp
  have h8 : 8 * form i j ν W W W W = 8 * (Critical.amplitude ν (2^(l n))^4 *
      form i j ν W W W W) * (((2^(l n) : ℕ) : ℝ)^3 * susceptibility ν (2^(l n)))^2 := by
    calc _ = 8 * form i j ν W W W W * (Critical.amplitude ν (2^(l n))^2 *
          (((2^(l n) : ℕ) : ℝ)^3 * susceptibility ν (2^(l n))))^2 := by rw [hA]; ring
      _ = _ := by ring
  change _ ≤ ε * (((2^(l n) : ℕ) : ℝ)^6 * axial i j ν (2^(l n)))^2
  rw [h8, hAx, mul_pow _ (_ * _), ← mul_assoc ε]
  exact mul_le_mul_of_nonneg_right hn1.le (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
