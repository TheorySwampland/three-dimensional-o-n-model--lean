module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Reading

/-! One-sided magnetic cylinders, projected to the zero plane of the
lattice, give vectors of the magnetic range in the ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Face

open Filter MeasureTheory Critical NonGaussian
open Recovery.Plane (Realization face face_le space Sides markov)
open Recovery.Strong.Mesh (field)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Plane.Embedding (lattice lattice_limit realVector equal_vector insert pull
  pull_complexVector)
open Recovery.Plane.Transport (embed embedded)
open Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_inner complexVector_mem)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (family Whole)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem norm_complex {Α : Type*} [MeasurableSpace Α] {m : Measure Α} (u : Lp ℝ 2 m) :
    ‖complexVector u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),complexVector_inner,real_inner_self_eq_norm_sq]
  exact Real.sqrt_sq (norm_nonneg _)

/-- A complex plane vector with a real representative has the ordinary
quadratic norm of this representative. -/
theorem norm_real {v : Whole ν} {f : Ω → ℝ} (hf : MemLp f 2 ν.toMeasure)
    (h : ⇑v.val =ᵐ[ν.toMeasure] fun σ => (f σ : ℂ)) :
    ‖v‖ = Eliminate.Origin.Cube.l2 ν.toMeasure f := by
  have he : v.val = complexVector (hf.toLp f) := Lp.ext (h.trans
    ((Complex.ofRealCLM.coeFn_compLp' _).trans (hf.coeFn_toLp.fun_comp Complex.ofRealCLM)).symm)
  change ‖v.val‖ = _
  rw [he,norm_complex,Eliminate.Origin.Cube.l2_eq_norm hf]

/-- The conditional mean of a real reading, as a vector on the plane. -/
theorem exists_mean {f : Ω → ℝ} (hf : MemLp f 2 ν.toMeasure) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ σ, ‖f σ‖ ≤ C) :
    ∃ v : Whole ν, ‖v‖ ≤ C ∧
      ⇑v.val =ᵐ[ν.toMeasure] fun σ => (ν.toMeasure[f | face] σ : ℂ) := by
  let u := condExpL2 ℝ ℝ face_le (hf.toLp f)
  refine ⟨⟨complexVector u.val,complexVector_mem u.property⟩,?_,?_⟩
  · change ‖complexVector u.val‖ ≤ C
    rw [norm_complex]
    refine (norm_condExpL2_coe_le face_le (hf.toLp f)).trans ?_
    have h := Lp.norm_le_of_ae_bound (p := 2) hC
      (hf.coeFn_toLp.mono fun σ hσ => (congrArg norm hσ).trans_le (hb σ))
    have h₁ : measureUnivNNReal ν.toMeasure = 1 := by
      simp only [measureUnivNNReal,measure_univ,ENNReal.toNNReal_one]
    rwa [h₁,NNReal.coe_one,Real.one_rpow,one_mul] at h
  · exact (Complex.ofRealCLM.coeFn_compLp' _).trans
      ((hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) face_le).mono fun σ h => congrArg Complex.ofReal h)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {μ : FieldLaw 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {U : Ultrafilter ℕ}
    {V V' : Set (QFTInfra.Foundation.Point 2)} {Y : Field 2 → ℝ}

theorem cylinder (q : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hu : (U : Filter ℕ) ≤ atTop)
    (hs : Sides V V') (hY : Cylinder V Y) :
    ∃ (y : Ultra.sections (family ν)) (x : space μ),
      (∀ i, ⇑(y.val i).val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[Y ∘ field S z (a i) | face] σ : ℂ)) ∧
      Ultra.vector U (lattice q x) = Ultra.vector U y := by
  obtain ⟨C,hC,hb⟩ := hY.bounded
  have hm (i : ℕ) : MemLp (Y ∘ field S z (a i)) 2 ν.toMeasure :=
    hY.memLp_comp ν.toMeasure (q.measurable i)
  choose y hy hy' using fun i => exists_mean (hm i) hC.le fun σ => hb (field S z (a i) σ)
  have hh : MemLp (μ.toMeasure[Y | zeroRecord]) 2 μ.toMeasure :=
    (hY.memLp μ.toMeasure).condExp one_le_two
  have hr : hh.toLp _ ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (stronglyMeasurable_condExp.aestronglyMeasurable.congr hh.coeFn_toLp.symm)
  let x : space μ := realVector (hh.toLp _) hr
  let w : Ultra.sections (family ν) := ⟨y,C,hy⟩
  refine ⟨w,x,hy',equal_vector q hu (lattice_limit q hν hS ha hl hn x) ?_⟩
  have hc := q.cylinder hν hS (markov hν hS ha hl hn) hs hY
  have hn' (i : ℕ) : MemLp (ν.toMeasure[Y ∘ field S z (a i) | face]) 2 ν.toMeasure :=
    (hm i).condExp one_le_two
  have ht : Tendsto (fun i => embed (q.mesh i) ((hn' i).toLp _)) atTop
      (𝓝 (embed q.field (hh.toLp _))) :=
    (Recovery.Plane.Transport.tendsto_iff
      (fun i => embedded (q.mesh i) (hn' i).coeFn_toLp)
      (embedded q.field hh.coeFn_toLp)).mpr hc
  have ht' := ((Complex.ofRealCLM.compLpL 2 ρ).continuous.tendsto _).comp ht
  have he (i : ℕ) : (y i).val = complexVector ((hn' i).toLp _) :=
    Lp.ext ((hy' i).trans ((Complex.ofRealCLM.coeFn_compLp' _).trans
      ((hn' i).coeFn_toLp.fun_comp Complex.ofRealCLM)).symm)
  change Tendsto (fun i => pull (q.mesh i) (y i).val) atTop
    (𝓝 (pull q.field (complexVector (hh.toLp _))))
  simp only [he,pull_complexVector]
  exact ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Face
end
