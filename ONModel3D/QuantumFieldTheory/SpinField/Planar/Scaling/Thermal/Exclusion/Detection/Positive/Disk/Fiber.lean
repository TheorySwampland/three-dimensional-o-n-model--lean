module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cut

/-! The exterior parameter carries the original Gibbs measure. The
square root of the resampling density implements the change of
measure in each exterior wave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Cross.Plane (State)

abbrev Bundle (h : ℕ) := Lp (Square.Space h) 2 vacuum

def coefficient (U : Exterior h) : Observable :=
  ⟨fun σ => Real.sqrt (weight h σ) * U.val σ,
    (weight h).continuous.sqrt.mul U.val.continuous⟩

def sectionOf (U : Exterior h) (x : Square.Space h) : Bundle h :=
  ContinuousMap.toLp 2 vacuum ℝ
    (⟨fun σ => coefficient U σ • x,(coefficient U).continuous.smul continuous_const⟩ :
      C(SpinConfiguration 2,Square.Space h))

theorem sectionOf_ae (U : Exterior h) (x : Square.Space h) :
    ⇑(sectionOf U x) =ᵐ[vacuum] fun σ => coefficient U σ • x :=
  ContinuousMap.coeFn_toLp vacuum _

theorem sectionOf_inner (U V : Exterior h) (x y : Square.Space h) :
    ⟪sectionOf U x,sectionOf V y⟫_ℝ = ⟪x,y⟫_ℝ * coupling U V := by
  rw [L2.inner_def,coupling,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [sectionOf_ae U x,sectionOf_ae V y] with σ hx hy
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right]
  simp only [coefficient,ContinuousMap.coe_mk,ContinuousMap.mul_apply]
  linear_combination (U.val σ * V.val σ * ⟪x,y⟫_ℝ) * Real.sq_sqrt (weight_pos h σ).le

theorem products_total (hh : 1 ≤ h) (u : State)
    (ht : ∀ i : Exterior h × Square.Space h, ⟪u,attach i.1 i.2⟫_ℝ = 0) : u = 0 :=
  total hh u fun U x => ht (U,x)

theorem exists_fiber (hh : 1 ≤ h) :
    ∃ R : State →ₗᵢ[ℝ] Bundle h, ∀ U : Exterior h, ∀ x, R (attach U x) = sectionOf U x := by
  obtain ⟨R,hR⟩ := transport (fun i : Exterior h × Square.Space h => attach i.1 i.2)
    (fun i => sectionOf i.1 i.2) (products_total hh)
    (fun i j => (sectionOf_inner _ _ _ _).trans (attach_inner hh _ _ _ _).symm)
  exact ⟨R,fun U x => hR (U,x)⟩

def fiber (hh : 1 ≤ h) : State →ₗᵢ[ℝ] Bundle h := (exists_fiber hh).choose

theorem fiber_attach (hh : 1 ≤ h) (U : Exterior h) (x : Square.Space h) :
    fiber hh (attach U x) = sectionOf U x :=
  (exists_fiber hh).choose_spec U x

theorem fiber_base (hh : 1 ≤ h) (x : Square.Space h) :
    ⇑(fiber hh ((extension hh).base x)) =ᵐ[vacuum] fun σ => coefficient (anchor h) σ • x := by
  change ⇑(fiber hh ((extension hh).base.toContinuousLinearMap x)) =ᵐ[vacuum] _
  rw [extension_base,fiber_attach]
  exact sectionOf_ae _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
