module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Extrapolate
import Mathlib.Tactic.Linarith

/-! The square bound on a deleted lattice record yields a row with
a power bound at the larger exponent used by the quadratic forecast.
The constant does not involve the number of bins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery (location)
open Recovery.Cell (information)
open Recovery.Block.Placement (outside)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Selection.Letter.Packet.Field.Plane
open Selection.Letter.Packet.Field.Plane.Vertex
  (ProbabilityRow predictedRow predicted_simplex quarterAperture rowDistance)
open scoped ENNReal Topology

theorem outside_half_subset_remote (x : Point 2) (r : Spacing) :
    outside (fun j => x j-r.val/2) (fun j => x j+r.val/2) ⊆
      remote x (quarterAperture r) := by
  intro y hy
  obtain ⟨j,hj⟩ := hy
  change r.val/4 < radius (y-x)
  have h := (norm_le_pi_norm (y-x) j).trans (Collision.norm_le_radius (y-x))
  rw [Stress.Geometry.interaction_radius,Real.norm_eq_abs,Pi.sub_apply] at h
  have hpos : 0 < r.val := r.property
  rcases hj with hj | hj
  · change y j < x j-r.val/2 at hj
    linarith only [hj,h,neg_le_abs (y j-x j),hpos]
  · change x j+r.val/2 < y j at hj
    linarith only [hj,h,le_abs_self (y j-x j),hpos]

theorem probability_power {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → ι → ℝ} (ha : ∀ᵐ ω ∂μ, ProbabilityRow (A ω))
    (hb : ∀ᵐ ω ∂μ, ProbabilityRow (B ω))
    (hA : ∀ i, AEStronglyMeasurable (fun ω => A ω i) μ)
    (hB : ∀ i, AEStronglyMeasurable (fun ω => B ω i) μ)
    {C a ε κ q : ℝ} {r : Spacing} (hC : 0 ≤ C) (ha₀ : 0 < a) (hr : r.val ≤ a)
    (hq : 1 ≤ q) (hκ : 1+κ ≤ (1+ε)/q)
    (h₂ : lpNorm (fun ω => rowDistance (A ω) (B ω)) 2 μ ≤ C*(r.val/a)^(1+ε)) :
    lpNorm (fun ω => rowDistance (A ω) (B ω)) (ENNReal.ofReal (2*q)) μ ≤
      (2*C^(1/q) / a^(1+κ))*r.val^(1+κ) := by
  have hm : AEStronglyMeasurable (fun ω => rowDistance (A ω) (B ω)) μ := by
    unfold rowDistance
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hA i).sub (hB i)).norm
  have hd : ∀ᵐ ω ∂μ, ‖rowDistance (A ω) (B ω)‖ ≤ 2 := by
    filter_upwards [ha,hb] with ω hw hv
    unfold rowDistance
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    calc
      _ ≤ ∑ i, (A ω i+B ω i) :=
        Finset.sum_le_sum fun i _ => by
          simpa only [abs_of_nonneg (hw.1 i),abs_of_nonneg (hv.1 i)] using abs_sub (A ω i) (B ω i)
      _ = 2 := by rw [Finset.sum_add_distrib,hw.2,hv.2]; norm_num
  have hratio : 0 < r.val/a := div_pos r.property ha₀
  have hratio' : r.val/a ≤ 1 := (div_le_one ha₀).2 hr
  calc
    _ ≤ 2*(C*(r.val/a)^(1+ε))^(1/q) := interpolate_variation hm hd h₂ hq
    _ = 2*C^(1/q)*(r.val/a)^((1+ε)/q) := by
      rw [Real.mul_rpow hC (Real.rpow_nonneg hratio.le _),← Real.rpow_mul hratio.le,div_eq_mul_inv (1+ε)]
      rw [one_div,mul_assoc]
    _ ≤ 2*C^(1/q)*(r.val/a)^(1+κ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hratio hratio' hκ)
        (mul_nonneg two_pos.le (Real.rpow_nonneg hC _))
    _ = _ := by rw [Real.div_rpow r.property.le ha₀.le,div_eq_mul_inv,div_eq_mul_inv]; ring

local notation "Ω" => SpinConfiguration 2

theorem limit_hole_prediction {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    (realization : Recovery.Plane.Realization ρ ν.toMeasure μ π G
      (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {x : Point 2} {r : Spacing} {C b ε κ q : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) (hr : r.val ≤ b)
    (hq : 1 ≤ q) (hκ : 1+κ ≤ (1+ε)/q)
    {A : Field 2 → ι → ℝ} {A₀ B : ℕ → Ω → ι → ℝ}
    (hProb : ∀ᵐ ω ∂μ.toMeasure, ProbabilityRow (A ω))
    (hA : ∀ i, MemLp (fun ω => A ω i) 2 μ.toMeasure)
    (hA₀ : ∀ n i, MemLp (fun σ => A₀ n σ i) 2 ν.toMeasure)
    (hmatch : ∀ i, Square ρ (fun n ξ => A₀ n (π n ξ) i) (fun ξ => A (G ξ) i))
    (hB : ∀ n, ∀ᵐ σ ∂ν.toMeasure, ProbabilityRow (B n σ))
    (hBface : ∀ n i, AEStronglyMeasurable[Recovery.Plane.face] (fun σ => B n σ i) ν.toMeasure)
    (hBext : ∀ n i, AEStronglyMeasurable[information (location (a n) ⁻¹'
      outside (fun j => x j-r.val/2) (fun j => x j+r.val/2))] (fun σ => B n σ i) ν.toMeasure)
    (hR : ∀ᶠ n in atTop, lpNorm (fun σ =>
      rowDistance (predictedRow ν.toMeasure Recovery.Plane.face (A₀ n) σ) (B n σ)) 2 ν.toMeasure
        ≤ C*(r.val/b)^(1+ε)) :
    ∃ f : Field 2 → ι → ℝ, (∀ᵐ ω ∂μ.toMeasure, ProbabilityRow (f ω)) ∧
      (∀ i, AEStronglyMeasurable[info Recovery.Plane.future] (fun ω => f ω i) μ.toMeasure) ∧
      (∀ i, AEStronglyMeasurable[info (remote x (quarterAperture r))]
        (fun ω => f ω i) μ.toMeasure) ∧
      lpNorm (fun ω => rowDistance (predictedRow μ.toMeasure zeroRecord A ω) (f ω))
        (ENNReal.ofReal (2*q)) μ.toMeasure ≤ (2*C^(1/q)/b^(1+κ))*r.val^(1+κ) := by
  have hpos : 0 < r.val := r.property
  have hhalf (j : Fin 3) : x j-r.val/2 < x j+r.val/2 := by linarith only [hpos]
  have hmove := Recovery.Separation.Boundary.Mesh.outside ha hhalf tendsto_const_nhds tendsto_const_nhds
  obtain ⟨f,hf,_,hfu,hfe,hcost⟩ := limit_prediction realization hν hS ha hl hn hmove
    hA hA₀ hmatch hB hBface hBext hR
  have hpred : ∀ᵐ ω ∂μ.toMeasure, ProbabilityRow (predictedRow μ.toMeasure zeroRecord A ω) :=
    predicted_simplex zeroRecord_le hProb (fun i => (hA i).aestronglyMeasurable)
  exact ⟨f,hf,hfu,fun i => (hfe i).mono (info_mono (outside_half_subset_remote x r)),
    probability_power hpred hf
      (fun _ => stronglyMeasurable_condExp.aestronglyMeasurable.mono zeroRecord_le)
      (fun i => (hfu i).mono (info_le _)) hC hb hr hq hκ hcost⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
