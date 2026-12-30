module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Channel.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Channel.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin.Passes

/-! A weakly null observation on the cut contributes nothing
between two strongly represented readings. Translate a normalized
insertion with side readings to this centered pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure Window)
open Wall.Separation.Patch (Reading Valid normalizedLaw)
open Stiffness.Markov (mirror reindex)
open Boundary (centered)
open Forward.Region (zone normal)
open Collar (table)
open Recovery (location)
open scoped Topology InnerProductSpace

local notation "Spin" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t w s a c δ : ℝ}
    {ι : Type*} {l : Filter ι} {U : Ultrafilter ι} {j : ι → ℕ}
    {X Y Z : ι → Reading} {M : ι → Pair}

open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Frame Space)
open Detection.Mixing (borel)
open Thermal.Dose.Transport.Physical.Sample (Strong)
open Wall.Separation.Patch (WeakZero normalized_source unitSource sourceScale)
open NonGaussian (betaChi)
open Wall.Separation.Patch.Density (behind)
open Plane.Heat (joined)

variable {P : Fiber} [CompleteSpace P.E] {C : Frame P (U:Filter ι)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Spin} {G : Ξ → Field 2} {r : Collar.Sample h ρ π G}
    {hν : IsFreeBoundaryState betaChi ν}

theorem response {A B : ι → Reading} {x y : P.E}
    (ha : Boundary.Access C (u ∘ j)) (hd : Boundary.Magnetic r hν j C)
    (hS : IsRawField S) (ht : 0 < t) (hw : 0 < outsideRadius w s)
    (hj : Tendsto j U atTop)
    (hm : ∀ i, Measurable (Z i)) (hb : ∀ i σ, |Z i σ| ≤ 1)
    (hs : ∀ᶠ i in U, DependsOn (Z i) (face h t w s (j i))) (hz : WeakZero h U j Z)
    (hA : ∀ᶠ i in U, Heat.Inward (A i)) (hB : ∀ᶠ i in U, Heat.Inward (B i))
    (hx : Strong C (fun i => borel 0 (A i)) x) (hy : Strong C (fun i => borel 0 (B i)) y) :
    Tendsto (fun i => ∫ σ, A i (reindex (mirror 2 0) σ) * B i σ *
      centered (level t u (j i)) (Z i) σ ∂vacuum) U (𝓝 0) := by
  refine (hd.face ha hS ht hw hj hm hb hs hz hx hy).congr' ?_
  filter_upwards [hs,hA,hB] with i hi hi' hi''
  exact (Heat.match_pair hi' hi'' ⟨(hm i).comp (continuous_shift _).measurable,
    fun _ => hb i _⟩ ((Boundary.centered_depends hw hi).mono
      (fun x hx => show x 2 = 0 from (Finset.mem_filter.mp hx).2))).symm

theorem centered_source {T : Pair} (hm : 0 < ((fieldMeasure T).mass:ℝ)) (m : ℕ)
    (Z : Reading) :
    (∫ σ, Z σ ∂(normalizedLaw (fieldMeasure T)).toMeasure) =
      ((fieldMeasure T).mass:ℝ)⁻¹ *
        ∫ σ, centered m T.source σ * centered m Z σ ∂vacuum := by
  rw [normalized_source hm,sourceScale,mul_assoc]
  refine congrArg (((fieldMeasure T).mass:ℝ)⁻¹ * ·) ?_
  rw [← integral_const_mul,← shift_integral (-(m:ℤ))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [← mul_assoc,unitSource,mul_div_cancel₀ _ (by positivity)]
  rfl

theorem unfolded (m : ℕ) (X : Reading) (σ : Spin) :
    folded true m X (reindex (mirror 2 0) σ) = centered m X σ := by
  have hh := Stiffness.Markov.reindex_symm (mirror 2 0) σ
  rw [Stiffness.Markov.mirror_symm] at hh
  exact congrArg (centered m X) hh

theorem normalize_response {A B : ι → Reading} {b : ι → ℕ} {d : ℝ} {N : ι → ℕ}
    (he : ∀ᶠ i in l, ∀ σ, centered (b i) (M i).source σ =
      d * behind ⌊δ*N i⌋₊ (A i) (reindex (mirror 2 0) σ) * behind ⌊δ*N i⌋₊ (B i) σ)
    (hm : ∃ q > (0:ℝ), Tendsto (fun i => ((fieldMeasure (M i)).mass:ℝ)) l (𝓝 q))
    (hv : Tendsto (fun i => ∫ σ,
      joined N δ A (fun i => folded true (b i) (X i)) i (reindex (mirror 2 0) σ) *
      joined N δ B (fun i => folded false (b i) (Y i)) i σ *
      centered (b i) (Z i) σ ∂vacuum) l (𝓝 0)) :
    Tendsto (fun i => ∫ σ, X i σ * Y i σ * Z i σ ∂(normalizedLaw (fieldMeasure (M i))).toMeasure)
      l (𝓝 0) := by
  obtain ⟨q,hq,hk⟩ := hm
  have hh := (hk.inv₀ hq.ne').mul (hv.const_mul d)
  rw [mul_zero,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [he,hk.eventually_const_lt hq] with i hi hk'
  rw [centered_source hk' (b i),← integral_const_mul]
  refine congrArg (((fieldMeasure (M i)).mass:ℝ)⁻¹ * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only [joined]
  rw [unfolded,hi]
  simp only [folded,Bool.false_eq_true,ite_false,centered,Function.comp_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
