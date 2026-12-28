module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Boundary

/-! Uniform one-sided tails under core resampling keep the
projected reference away from zero on the actual plane. -/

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

namespace Gibbs

open Cross.Plane (State value agrees)
open Disk.Cone (part part_ae)

theorem low_mass (v : State) {δ C : ℝ} (hc : 0 ≤ C) (hd : C*δ ≤ 1/2) :
    vacuum.real (low v δ) ≤
      (2 * ‖Lp.posPart (Cross.Plane.embed (origin - C • v))‖)^2 := by
  let a := Cross.Plane.embed origin
  let b := Cross.Plane.embed v
  rw [← part_mass (low_measurable v δ),map_sub,map_smul]
  refine pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_mul_norm_of_ae_le_mul ?_) 2
  filter_upwards [Lp.coeFn_sub a (C • b),Lp.coeFn_smul C b,Lp.coeFn_posPart (a - C • b),
    constant,agrees v,part_ae (low_measurable v δ) a] with σ ha hb hp hx hy ht
  change a σ = 1 at hx
  change b σ = value v σ at hy
  rw [ht]
  by_cases hm : σ ∈ low v δ
  · rw [Set.indicator_of_mem hm,hx,hp,ha,Pi.sub_apply,hb,Pi.smul_apply,smul_eq_mul,
      hx,hy,Real.norm_of_nonneg (le_max_right ..),norm_one]
    have hh := (mul_le_mul_of_nonneg_left (show value v σ < δ from hm).le hc).trans hd
    linarith only [hh,le_max_left (1 - C * value v σ) 0]
  rw [Set.indicator_of_notMem hm,norm_zero]
  positivity

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {S : ∀ i, Split.Mask (d i)}
  {hd : ∀ i, 1 ≤ d i}

/-- A uniform upper tail of the vacuum wave measured against
independent core resampling at fixed rim. -/
def Tight (u : Ultrafilter ι) (S : ∀ i, Split.Mask (d i)) (hd : ∀ i, 1 ≤ d i) : Prop :=
  ∀ ε > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ᶠ i in u, tail (S i) (hd i) K ≤ ε

theorem Tight.lower (ht : Tight u S hd) :
    LowerTail u (fun i => (column (S i)).reference (hd i)) := by
  intro ε he
  obtain ⟨K,hk,hh⟩ := ht (ε/4) (by positivity)
  let C := 2*K^2
  let δ := (1/2)/(C+1)
  have hc : 0 ≤ C := by unfold C; positivity
  have hd' : 0 < δ := by unfold δ; positivity
  have hδ : C*δ ≤ 1/2 := by
    have ha : δ * (C+1) = 1/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [ha,hd']
  refine ⟨δ,hd',?_⟩
  filter_upwards [hh] with i hi
  refine (low_mass _ hc hδ).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have hl := tail_bound (S i) (hd i) hk
  unfold C
  linarith only [hi,hl]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
