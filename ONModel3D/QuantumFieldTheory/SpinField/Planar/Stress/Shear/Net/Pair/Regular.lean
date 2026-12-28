module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Turn
import Mathlib.MeasureTheory.Integral.Pi

/-! Compact physical supports allow the finite angular sums and the
two magnetic colors to pass through the same ordinary integral. -/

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
open Shear.Positive (Fits places scaled)

theorem mass_support (f g : RealTest) {y : Config 2 2} (hy : y ∈ tsupport (mass f g)) :
    Supported f g y := by
  have hC : IsClosed {y | Supported f g y} := by
    change IsClosed (((fun p : Config 2 2 => p 0) ⁻¹' tsupport ⇑f) ∩
      ((fun p : Config 2 2 => p 1) ⁻¹' tsupport ⇑g))
    exact ((isClosed_tsupport ⇑f).preimage (continuous_apply 0)).inter
      ((isClosed_tsupport ⇑g).preimage (continuous_apply 1))
  refine closure_minimal (s := Function.support (mass f g))
    (t := {u | Supported f g u}) ?_ hC hy
  intro z hz
  change f (z 0) * g (z 1) ≠ 0 at hz
  exact ⟨subset_tsupport f (left_ne_zero_of_mul hz), subset_tsupport g (right_ne_zero_of_mul hz)⟩

theorem mass_compact (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    HasCompactSupport (mass f g) := by
    have hp := isCompact_pi_infinite (s := fun i : Fin 2 => tsupport ⇑(![f,g] i))
      (by intro i; fin_cases i; exact hf; exact hg)
    refine hp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hp.isClosed)
    intro y hy
    have hm : mass f g y ≠ 0 := hy
    intro i
    fin_cases i
    · exact subset_tsupport f (left_ne_zero_of_mul hm)
    · exact subset_tsupport g (right_ne_zero_of_mul hm)

theorem mass_continuous (f g : RealTest) : Continuous (mass f g) :=
  (f.continuous.comp (continuous_apply 0)).mul (g.continuous.comp (continuous_apply 1))

theorem mass_integrable (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    Integrable (mass f g) :=
  (mass_continuous f g).integrable_of_hasCompactSupport (mass_compact hf hg)

theorem mass_norm (f g : RealTest) :
    (∫ y, ‖mass f g y‖) = (∫ y, |f y|) * ∫ y, |g y| := by
  have hh := integral_fin_nat_prod_volume_eq_prod (n := 2)
    (E := fun _ => Point 2) (𝕜 := ℝ) (fun i y => |(![f,g] i : RealTest) y|)
  simpa only [mass, Real.norm_eq_abs, abs_mul, Fin.prod_univ_two, cons_val_zero, cons_val_one]
    using hh

theorem relative_continuous {y : Config 2 2} (hx : y 0 ≠ x) (hy : y 1 ≠ x) :
    ContinuousAt (relative x) y := by
  have hc (j : Fin 2) (hj : y j ≠ x) :
      ContinuousAt (fun p : Config 2 2 => inversion (p j - x)) y :=
    (Insertion.Radial.inv_continuousAt (sub_ne_zero.mpr hj)).comp
      (f := fun p : Config 2 2 => p j - x)
      ((continuous_apply j).sub continuous_const).continuousAt
  exact (hc 0 hx).prodMk_nhds (hc 1 hy)

theorem weight_continuous (Δ : ℝ) {v : Points} (hv : Proper v.1 v.2) :
    ContinuousAt (weight Δ) v := by
  have h₁ := (continuous_radius.comp continuous_fst).continuousAt
    (x := v)
  have h₂ := (continuous_radius.comp continuous_snd).continuousAt
    (x := v)
  exact (h₁.rpow_const (p := 2*Δ) (Or.inl (radius_pos hv.1).ne')).mul
    (h₂.rpow_const (p := 2*Δ) (Or.inl (radius_pos hv.2.1).ne'))

theorem orient_continuous (i : Fin 4) (s : Bool) : Continuous (orient i s) := by
  unfold orient
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (continuous_const.matrix_mulVec continuous_fst).prodMk
      (continuous_const.matrix_mulVec continuous_snd)
  · exact (continuous_const.matrix_mulVec continuous_snd).prodMk
      (continuous_const.matrix_mulVec continuous_fst)

theorem orient_fits (i : Fin 4) (s : Bool) {v : Points}
    (h : Fits v.1 v.2 r.val) :
    Fits (orient i s v).1 (orient i s v).2 r.val := by
  cases s
  · exact h.turns i
  · simpa only [orient, frame, ↓reduceIte, neg_mulVec]
      using (h.turns i).reverse

theorem atom_continuous (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (a : Fin 2) {v : Points} (h : Fits v.1 v.2 r.val) :
    ContinuousAt (fun u => atom K Δ a u r.val) v := by
  have hs := (Insertion.Radial.state_smooth hc ![a,a] (h.good r.property le_rfl)).continuousAt
  have hq : Continuous (fun z : Points => places z.1 z.2 r.val) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [places] <;> fun_prop
  exact (continuousAt_const (y := r.val ^ (2*Δ))).smul
    (hs.comp (f := fun z : Points => places z.1 z.2 r.val) hq.continuousAt)

theorem Far.ne {y : Config 2 2} (h : Far x r f g) (hy : Supported f g y) :
    y 0 ≠ x ∧ y 1 ≠ x := by
  constructor
  · intro he
    have hh := r.property.trans (h.first _ hy.1)
    rw [he,sub_self] at hh
    norm_num [radius] at hh
  · intro he
    have hh := r.property.trans (h.second _ hy.2)
    rw [he,sub_self] at hh
    norm_num [radius] at hh

theorem response_integrable (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (h : Far x r f g) (V : Magnetic K Δ) (a : Fin 2) (i : Fin 4) (s : Bool) :
    Integrable (movedResponse K Δ V x r.val f g a i s) := by
  let F := fun y => weight Δ (relative x y) *
    ⟪V,atom K Δ a (orient i s (relative x y)) r.val⟫
  have hh : HasCompactSupport (fun y => mass f g y * F y) :=
    (mass_compact h.left h.right).mul_right
  apply Continuous.integrable_of_hasCompactSupport _ hh
  apply continuous_of_tsupport
  intro y hy
  have hy' := mass_support f g (tsupport_mul_subset_left (f := mass f g) (g := F) hy)
  have hp := h.fits hy'
  obtain ⟨h₁,h₂⟩ := h.ne hy'
  have hw := relative_continuous h₁ h₂
  have hu := (orient_continuous i s).continuousAt.comp hw
  have hk := (atom_continuous hc a (orient_fits i s hp)).comp (f := orient i s ∘ relative x) hu
  exact (mass_continuous f g).continuousAt.mul (((weight_continuous Δ hp.proper).comp hw).mul
    ((continuousAt_const (y := V)).inner hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair
end
