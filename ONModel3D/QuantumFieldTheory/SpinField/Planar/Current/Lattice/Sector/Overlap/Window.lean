module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Dose

/-!
# Moments of a smeared mirror overlap

Average the product over mirror pairs, in magnetic units, over a cube that
stays away from the mirror. The square of the two-point function is summable
on the scale of the cube, so every moment is bounded uniformly in the scale.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory Filter
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold (leg M M_injective M_mem)
open Stress.Fixed.Construction.Displacement.Report.White (bubble_le outside floor_geometry)
open Stress.Fixed.Construction.Displacement.Report.White.Price
open QFTInfra.Field.CorrelationFunction
open Threshold (boxSum_pos twoPoint_nonneg)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M' : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K' : Kernel 2} {Δ : ℝ} {K r ρ : ℕ} {c : Site}

/-- The average overlap on a cube of radius ρ around c, in magnetic units. -/
def smear (z : Spacing → Spacing) (r ρ : ℕ) (c : Site) (i : Fin 2) : Observable :=
  ((z (mesh r)).val ^ 2 / (box ρ).card) • ∑ v ∈ box ρ, overlap i (c + v)

theorem smear_continuous (z : Spacing → Spacing) (r ρ : ℕ) (c : Site) (i : Fin 2) :
    Continuous (smear z r ρ c i) := by
  unfold smear
  have he : (∑ v ∈ box ρ, overlap i (c + v)) = fun σ => ∑ v ∈ box ρ, overlap i (c + v) σ :=
    funext fun σ => Finset.sum_apply _ _ _
  rw [he]
  exact continuous_const.smul (continuous_finsetSum _ fun v _ => overlap_continuous i (c + v))

theorem smear_invariant (z : Spacing → Spacing) (r ρ : ℕ) (c : Site) (i : Fin 2) :
    Invariant (smear z r ρ c i) :=
  (Invariant.sum fun v _ => overlap_invariant i (c + v)).smul _

/-- The cube has the size of r, lies at distance of order r and stays in
front of the mirror. -/
structure Placed (K r ρ : ℕ) (c : Site) : Prop where
  size : r ≤ K * ρ
  inner : ∀ v ∈ box ρ, c + v ∈ box (K * r)
  front : ∀ v ∈ box ρ, (r : ℤ) ≤ K * (c + v) 0

/-- The two ends of a mirror pair. -/
def place (c : Site) (b : Fin 2) (x : Site) : Site := if b = 0 then c + x else M (c + x)

theorem place_injective (c : Site) (b : Fin 2) : Function.Injective (place c b) := by
  unfold place
  split
  · exact add_right_injective c
  · exact M_injective.comp (add_right_injective c)

theorem Placed.mem (h : Placed K r ρ c) (b : Fin 2) {x : Site} (hx : x ∈ box ρ) :
    place c b x ∈ box (K * r) := by
  unfold place
  split
  · exact h.inner x hx
  · exact M_mem.mpr (h.inner x hx)

theorem Placed.near (h : Placed K r ρ c) (b d : Fin 2) {x y : Site} (hx : x ∈ box ρ)
    (hy : y ∈ box ρ) : place c d y - place c b x ∈ box (2 * (K * r)) := by
  rw [box_mem_iff]
  intro i
  have h₁ := (box_mem_iff _ _).mp (h.mem d hy) i
  have h₂ := (box_mem_iff _ _).mp (h.mem b hx) i
  rw [Pi.sub_apply]
  constructor <;> push_cast at * <;> omega

theorem Placed.far (h : Placed K r ρ c) (hK : 0 < K) (hr : 0 < r) {b d : Fin 2} (hbd : b ≠ d)
    {x y : Site} (hx : x ∈ box ρ) (hy : y ∈ box ρ) :
    place c d y - place c b x ∉ box (r / K) := by
  intro he
  have h₀ := (box_mem_iff _ _).mp he 0
  have h₁ := h.front x hx
  have h₂ := h.front y hy
  have h₃ : ((K * (r / K) : ℕ) : ℤ) ≤ r := by exact_mod_cast Nat.mul_div_le r K
  have hk : (0 : ℤ) < K := by exact_mod_cast hK
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  push_cast at h₃
  rw [Pi.sub_apply] at h₀
  have hc : (place c d y 0 = (c + y) 0 ∧ place c b x 0 = -(c + x) 0) ∨
      (place c d y 0 = -(c + y) 0 ∧ place c b x 0 = (c + x) 0) := by
    by_cases hd : d = 0
    · have hb : b ≠ 0 := fun e => hbd (e.trans hd.symm)
      exact .inl ⟨by rw [place, ite_eq_left hd], by rw [place, ite_eq_right hb, Fold.M_zero]⟩
    · have hb : b = 0 := by omega
      exact .inr ⟨by rw [place, ite_eq_right hd, Fold.M_zero], by rw [place, ite_eq_left hb]⟩
  rcases hc with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁, e₂] at h₀
    have := mul_le_mul_of_nonneg_left h₀.2 hk.le
    push_cast at this
    nlinarith only [this, h₁, h₂, h₃, hr']
  · rw [e₁, e₂] at h₀
    have := mul_le_mul_of_nonneg_left h₀.1 hk.le
    push_cast at this
    nlinarith only [this, h₁, h₂, h₃, hr']

/-- The overlap in the notation of the paired moment bound. -/
theorem smear_eq (z : Spacing → Spacing) (r ρ : ℕ) (c : Site) (i : Fin 2) (t : ℝ)
    (σ : SpinConfiguration 2) :
    Reflection.overlap (fun b (v : ↥(box ρ)) => place c b v.val) (fun _ => i)
      (t * ((z (mesh r)).val ^ 2 / (box ρ).card)) σ = t * smear z r ρ c i σ := by
  unfold Reflection.overlap smear
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_assoc]
  refine congrArg (fun s => t * ((z (mesh r)).val ^ 2 / ((box ρ).card : ℝ) * s)) ?_
  exact Finset.sum_coe_sort (box ρ) (fun x => overlap i (c + x) σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
