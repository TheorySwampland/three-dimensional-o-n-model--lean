module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Measurement

/-! Uniform cutoffs for square-integrable row values. Only the missing
second moment enters the approximation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic probe Vector Test)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

variable {v : Magnetic Q} {G : Field 2 → ℝ} {hS : IsRawField S}

def cap (hG : Continuous G) (n : ℕ) : Test :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => max (-(n : ℝ)) (min n (G ω)))
    (continuous_const.max (continuous_const.min hG)) n fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_left _ _)⟩

theorem cap_cost (hG : Continuous G) (n : ℕ) (ω : Field 2) :
    (G ω - cap hG n ω)^2 ≤ (G ω)^2 - (cap hG n ω)^2 := by
  let x := G ω
  have hp : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  suffices 0 ≤ cap hG n ω * (G ω - cap hG n ω) by linarith only [this]
  change 0 ≤ max (-(n:ℝ)) (min n x) * (x - max (-(n:ℝ)) (min n x))
  rcases le_total (n:ℝ) x with h | h
  · rw [min_eq_left h,max_eq_right (neg_le_self hp)]
    exact mul_nonneg hp (sub_nonneg.mpr h)
  rw [min_eq_right h]
  rcases le_total (-(n:ℝ)) x with hx | hx
  · rw [max_eq_right hx,sub_self,mul_zero]
  rw [max_eq_left hx]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp) (sub_nonpos.mpr hx)

theorem field_square (he : ⇑v =ᵐ[Q.toMeasure] G) :
    ‖v‖^2 = ∫ ω, G ω ^ 2 ∂Q.toMeasure := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae (he.mono fun ω hω => ?_)
  dsimp only
  rw [hω,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem cap_tail (hG : Continuous G) (he : ⇑v =ᵐ[Q.toMeasure] G) :
    Tendsto (fun n => ‖probe Q (cap hG n)‖^2) atTop (𝓝 (‖v‖^2)) := by
  have hh := (Lp.memLp v).ae_eq he
  have hi := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hh
  simp only [Thermal.Bond.probe_sq,field_square he]
  refine tendsto_integral_of_dominated_convergence (fun ω => G ω ^ 2)
    (fun n => ((cap hG n) * cap hG n).continuous.aestronglyMeasurable) hi
    (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · change ‖cap hG n ω * cap hG n ω‖ ≤ _
    rw [← sq,Real.norm_of_nonneg (sq_nonneg _)]
    linarith only [cap_cost hG n ω,sq_nonneg (G ω - cap hG n ω)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |G ω|] with n hn
  have hb : cap hG n ω = G ω := by
    change max (-(n:ℝ)) (min n (G ω)) = _
    rw [min_eq_right (abs_le.mp hn).2,max_eq_right (abs_le.mp hn).1]
  change G ω ^ 2 = cap hG n ω * cap hG n ω
  rw [hb,sq]

theorem field_tail (hG : Continuous G) (he : ⇑v =ᵐ[Q.toMeasure] G) (n : ℕ) :
    ‖v - probe Q (cap hG n)‖^2 ≤ ‖v‖^2 - ‖probe Q (cap hG n)‖^2 := by
  let F := cap hG n
  have hp := BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F
  have hm : Integrable (fun ω => G ω ^ 2) Q.toMeasure :=
    (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp ((Lp.memLp v).ae_eq he)
  have hf : Integrable (fun ω => F ω ^ 2) Q.toMeasure :=
    (memLp_two_iff_integrable_sq F.continuous.aestronglyMeasurable).mp
      ((Lp.memLp (probe Q F)).ae_eq hp)
  have hv : ⇑(v - probe Q F) =ᵐ[Q.toMeasure] fun ω => G ω - F ω :=
    (Lp.coeFn_sub v _).trans (he.sub hp)
  rw [field_square hv,field_square he,field_square (v := probe Q F) hp,← integral_sub hm hf]
  refine integral_mono ?_ (hm.sub hf) (cap_cost hG n)
  exact (memLp_two_iff_integrable_sq (hG.sub F.continuous).aestronglyMeasurable).mp
    ((Lp.memLp _).ae_eq hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
