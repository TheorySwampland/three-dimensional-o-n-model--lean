module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Branching

/-! The reference side of the product transfer uses only
ordinary fixed field tests. Its varying remote reading is paired
after projecting the inner magnetic decision to the retained ring. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
  {I : Type*} {g : Sheet h l j t I} {x : Ω → I → ℝ}
  {L B H J R : ι → Set Site} {ρ : ι → Measure Spin}

def Carries (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (g : Sheet h l j t I) (B : ι → Set Site) (ρ : ι → Measure Spin)
    (M : ProbabilityMeasure Ω) (x : Ω → I → ℝ) (z : Ω → Field 2) : Prop :=
  ∀ Y : ι → Reading, (∀ i, Valid (Y i)) → (∀ᶠ i in l, DependsOn (Y i) (B i)) →
    ∀ y, ProjectsField h l j Y y → ∀ F : Decision I,
      Tendsto (fun i => ∫ σ, g.score F i σ * Y i σ ∂ρ i) l
        (𝓝 (∫ ω, F.read (x ω) * y (z ω) ∂M.toMeasure))

theorem retained_product {H J L : Set Site} {X Y : Reading}
    (hs : L ∩ H ⊆ J) (hx : Valid X) (hy : Valid Y) (hl : DependsOn X L)
    (hh : DependsOn Y H) :
    (∫ σ, X σ * Y σ ∂replaced H J) = ∫ σ, predictOld J X σ * Y σ ∂vacuum := by
  have he : ∀ᵐ σ ∂vacuum, ∀ᵐ τ ∂redraw J σ, X (paste H (σ,τ)) = X τ :=
    Measure.ae_ae_of_ae_compProd (pasted_right hs hl)
  simp_rw [mul_comm _ (Y _)]
  rw [show replaced H J = resample vacuum H J from rfl,integral_resample _ _ _ (hy.mul hx)]
  refine integral_congr_ae ?_
  filter_upwards [he] with σ hσ
  exact (average_factor J X hh σ).trans (congrArg (Y σ * ·) (integral_congr_ae hσ))

theorem Carries.reference (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (hl : g.On L)
    (hs : ∀ᶠ i in l, L i ∩ H i ⊆ J i ∧ B i ⊆ H i) (hr : Recovers h l j t J R)
    (hx : Measurable x) (hz : Measurable z) (hq : M.toMeasure.map z = Q.toMeasure)
    (hf : ∀ F : Decision I, FixedJoint h l j (fun i => predictOld (J i) (g.score F i))
      M z (fun ω => F.read (x ω))) :
    Carries h l j g B (fun i => replaced (H i) (J i)) M x z := by
  intro Y hv hb y hy F
  have ht := hr.strong hS (g.valid hS F) (g.strong F)
  refine ((hf F).pair hν hS hj (fun i => predictOld_valid _ (g.valid hS _ i))
    ht hv hy (F.measurable.comp hx) (fun _ => F.bound _) hz hq).congr' ?_
  filter_upwards [hs,hl.decision F,hb] with i hi hi' hu
  exact (retained_product hi.1 (g.valid hS F i) (hv i) hi' (hu.mono hi.2)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
