module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Regular

/-! The projected inner products are the same finite contrasts as
for the magnetic detector. The east-west reference is common to all
the rotated pairs and cancels before the norm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic Points Proper)
open Insertion.Radial (state inv_ne inv_radius inv_injective)
open Stress.Geometry

variable {x : Point 2} {r : Spacing} {f g : RealTest}

open Matrix
open Shear.Positive (vacuum projection scaled average oddPart fluctuation residual
  half mid mean reference half_turn)

def reading (K : Kernel 2) (Δ : ℝ) (V : Magnetic K Δ) (t : ℝ)
    (v : Points) (i : Fin 4) (s : Bool) : ℝ :=
  ⟪V,scaled K Δ (orient i s v).1 (orient i s v).2 t⟫

def projected (K : Kernel 2) (Δ : ℝ) (V : Magnetic K Δ) (t : ℝ)
    (v : Points) (i : Fin 4) (k : Fin 3) : ℝ :=
  ⟪V,projection K Δ k (orient i false v) t⟫

variable {v : Points} {t : ℝ} {k : Fin 3}

theorem orient_identity (v : Points) : orient 0 false v = v := by
  simp [orient,frame,Positive.turn]

theorem orient_sign (i : Fin 4) (v : Points) :
    orient i true v = (-(orient i false v).2,-(orient i false v).1) := by
  simp [orient, frame, neg_mulVec]

theorem mid_orient (i : Fin 4) (v : Points) :
    radius (mid (orient i false v)) = radius (mid v) :=
  half_turn i v.1 v.2

theorem extraction (K : Kernel 2) (Δ : ℝ) (V : Magnetic K Δ) (t : ℝ)
    (v : Points) (i : Fin 4) (hz : k = 2 → ⟪V,vacuum K Δ⟫ = 0) :
    extract k i (reading K Δ V t v) = 2 *
      (projected K Δ V t v 0 k - if k = 0 then projected K Δ V t v i k else 0) := by
  fin_cases k
  · change reading K Δ V t v 0 false + reading K Δ V t v 0 true -
      (reading K Δ V t v i false + reading K Δ V t v i true) =
      2 * (⟪V,residual K Δ (orient 0 false v) t⟫ -
      ⟪V,residual K Δ (orient i false v) t⟫)
    simp only [reading, Positive.residual, Positive.average, mid_orient, orient_sign,
      inner_sub_right, real_inner_smul_right, inner_add_right]
    ring
  · change reading K Δ V t v 0 false - reading K Δ V t v 0 true =
      2 * (⟪V,(1/2 : ℝ) • oddPart K Δ (orient 0 false v).1
      (orient 0 false v).2 t⟫ - 0)
    simp only [reading, oddPart, orient_sign, real_inner_smul_right, inner_sub_right,
      sub_zero]
    ring
  · have hv : ⟪V,vacuum K Δ⟫ = 0 := hz rfl
    change 2 * ⟪V,scaled K Δ (orient 0 false v).1 (orient 0 false v).2 t⟫ =
      2 * (⟪V,fluctuation K Δ (orient 0 false v) t⟫ - 0)
    rw [fluctuation, inner_sub_right, real_inner_smul_right, hv, mul_zero, sub_zero, sub_zero]

theorem extraction_le (V : Magnetic K Δ) (i : Fin 4)
    (hz : k = 2 → ⟪V,vacuum K Δ⟫ = 0)
    {R : ℝ} (hR : ∀ j, ‖projection K Δ k (orient j false v) t‖ ≤ R) :
    ‖extract k i (reading K Δ V t v)‖ ≤ 4 * (‖V‖ * R) := by
  have hq (j : Fin 4) : ‖projected K Δ V t v j k‖ ≤ ‖V‖ * R :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR j) (norm_nonneg _))
  rw [extraction K Δ V t v i hz, norm_mul, Real.norm_of_nonneg zero_le_two]
  have hu : ‖(if k = 0 then projected K Δ V t v i k else 0)‖ ≤ ‖V‖ * R := by
    split
    · exact hq i
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hq i)
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hq 0) hu))
    zero_le_two).trans_eq (by ring)

def sample (K : Kernel 2) (Δ : ℝ) (V : Magnetic K Δ) (x : Point 2) (t : ℝ)
    (f g : RealTest) (i : Fin 4) (s : Bool) (y : Config 2 2) : ℝ :=
  mass f g y * (weight Δ (relative x y) * reading K Δ V t (relative x y) i s)

theorem sample_eq (K : Kernel 2) (Δ : ℝ) (V : Magnetic K Δ) (x : Point 2) (t : ℝ)
    (f g : RealTest) (i : Fin 4) (s : Bool) (y : Config 2 2) :
    sample K Δ V x t f g i s y = ∑ a, movedResponse K Δ V x t f g a i s y := by
  simp only [sample, reading, scaled, inner_sum, Finset.mul_sum, movedResponse, atom]

theorem sample_integrable (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (h : Far x r f g) (V : Magnetic K Δ) (i : Fin 4) (s : Bool) :
    Integrable (sample K Δ V x r.val f g i s) := by
  rw [funext (sample_eq K Δ V x r.val f g i s)]
  exact integrable_finsetSum _ (fun a _ => response_integrable hc h V a i s)

open Scaling QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem sample_inner (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (P : localSpace μ x r.val) (hf : Far x r f g) (i : Fin 4) (s : Bool) :
    ⟪(P : Space μ), oriented hm x f g i s⟫ =
      ∫ y, sample K Δ (Window.contraction hν hS h hm x r P) x r.val f g i s y := by
  have hc := magneticExtension_conformal hν hS h
  let V := Window.contraction hν hS h hm x r P
  rw [oriented,neutral,inner_sum]
  simp_rw [moved_read hν hS h hm P hf i s, sample_eq]
  exact (integral_finsetSum _ (fun a _ => response_integrable hc hf V a i s)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair
end
