module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.TransverseTable
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Transport

/-! The lattice curl of a smooth vector test, with central differences over one
lattice spacing. At bond midpoints it is a sum of increments of tables on the faces,
so its lattice divergence vanishes identically. It converges to the smooth curl. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse

open Filter MeasureTheory QFTInfra.Foundation Ward LineDeriv
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative tendsto_shift_quotient)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

/-- The central difference over one lattice spacing. -/
def central (r : Scale) (j : Fin 3) (f : RealTest) : RealTest :=
  r.val • (shiftProbe (-half r j) f - shiftProbe (half r j) f)

/-- The curl with central differences, with cyclic indices. -/
def latticeCurl (r : Scale) (h : Fin 3 → RealTest) : Fin 3 → RealTest := fun i =>
  central r (i+1) (h (i+2)) - central r (i+2) (h (i+1))

theorem compact_shift {f : RealTest} (hf : HasCompactSupport (⇑f)) (z : Point 2) :
    HasCompactSupport (⇑(shiftProbe z f)) := hf.comp_homeomorph (Homeomorph.subRight z)

theorem compact_sub {f g : RealTest} (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    HasCompactSupport (⇑(f - g)) := HasCompactSupport.sub hf hg

theorem compact_smul {f : RealTest} (hf : HasCompactSupport (⇑f)) (c : ℝ) :
    HasCompactSupport (⇑(c • f)) := HasCompactSupport.smul_left (f := fun _ => c) hf

theorem compact_central {f : RealTest} (hf : HasCompactSupport (⇑f)) (r : Scale) (j : Fin 3) :
    HasCompactSupport (⇑(central r j f)) :=
  compact_smul (compact_sub (compact_shift hf _) (compact_shift hf _)) _

theorem compact_latticeCurl {h : Fin 3 → RealTest} (hh : Compact h) (r : Scale) :
    Compact (latticeCurl r h) := fun _ =>
  compact_sub (compact_central (hh _) r _) (compact_central (hh _) r _)

theorem tendsto_central (j : Fin 3) (f : RealTest) :
    Tendsto (fun r : Scale => central r j f) atTop (𝓝 (axisDerivative j f)) := by
  let e : Point 2 := Pi.single j 1
  have hr : Tendsto (fun r : Scale => (2 * r.val)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun r =>
      inv_ne_zero (mul_ne_zero two_ne_zero r.property.ne')⟩
    exact ((tendsto_Ioi_atTop.mp tendsto_id).const_mul_atTop two_pos).inv_tendsto_atTop
  have hz : f.compSubConstCLM ℝ (0 : Point 2) = f := by
    ext y
    simp
  have h (w : Point 2) := (tendsto_shift_quotient w f 0).comp hr
  have h1 := h (-e)
  have h2 := h e
  simp only [zero_smul, hz, zero_add, neg_neg] at h1 h2
  have hd : (∂_{-e} f : RealTest) = -∂_{e} f := lineDerivOp_left_neg e f
  have h3 := (h1.sub h2).const_smul ((1:ℝ)/2)
  rw [hd, sub_neg_eq_add, ← two_smul ℝ, smul_smul, show (1:ℝ)/2 * 2 = 1 by norm_num, one_smul] at h3
  refine h3.congr fun r => ?_
  ext y
  simp only [Function.comp_apply, inv_inv, central, smul_apply, sub_apply, smul_eq_mul, half, e,
    smul_neg, shiftProbe]
  ring

theorem tendsto_latticeCurl (h : Fin 3 → RealTest) (i : Fin 3) :
    Tendsto (fun r : Scale => sampleNorm (latticeCurl r h i - curl h i)) atTop (𝓝 0) := by
  have hc := (tendsto_central (i+1) (h (i+2))).sub (tendsto_central (i+2) (h (i+1)))
  have hs := (continuous_sampleNorm.tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr hc)
  rw [map_zero] at hs
  exact hs

theorem finite_site {f : RealTest} (hf : HasCompactSupport (⇑f)) (r : Scale) :
    {x : Site | f (samplePoint r x) ≠ 0}.Finite := by
  have h := finite_bond (compact_shift hf (half r 0)) r 0
  refine h.subset fun x hx => ?_
  change shiftProbe (half r 0) f (bondPoint r 0 x) ≠ 0
  rwa [shiftProbe_apply, bondPoint, half, add_sub_cancel_right]

/-- The normalized values of the component normal to a face at the face center. -/
def faceTable (r : Scale) (j : Fin 3) (f : RealTest) (hf : HasCompactSupport (⇑f)) : Site →₀ ℝ :=
  Finsupp.onFinset (finite_site (compact_shift hf (-(half r (j+1) + half r (j+2)))) r).toFinset
    (fun x => r.val ^ (-(3:ℝ)/2) * (r.val *
      shiftProbe (-(half r (j+1) + half r (j+2))) f (samplePoint r x))) fun x hx => by
        rw [Set.Finite.mem_toFinset]
        exact right_ne_zero_of_mul (right_ne_zero_of_mul hx)

theorem faceTable_apply (r : Scale) (j : Fin 3) (f : RealTest) (hf : HasCompactSupport (⇑f))
    (x : Site) : faceTable r j f hf x = r.val ^ (-(3:ℝ)/2) * (r.val *
      f (samplePoint r x + (half r (j+1) + half r (j+2)))) := by
  rw [← sub_neg_eq_add, ← shiftProbe_apply]
  rfl

theorem increment_apply (a : Site →₀ ℝ) (l : Fin 3) (x : Site) :
    increment a l x = a (x - Pi.single l 1) - a x := by
  have hm := Finsupp.mapDomain_apply_of_injective (add_left_injective (Pi.single l 1 : Site)) a
    (x - Pi.single l 1)
  rw [sub_add_cancel] at hm
  rw [increment, Finsupp.sub_apply]
  exact congrArg (· - a x) hm

theorem samplePoint_sub_single (r : Scale) (x : Site) (l : Fin 3) :
    samplePoint r (x - Pi.single l 1) = samplePoint r x - (half r l + half r l) := by
  funext j
  by_cases hj : j = l
  · subst j
    simp [samplePoint, half, sub_div]
    ring
  · simp [samplePoint, half, hj]

/-- The lattice curl at bond midpoints is a sum of increments of face tables. -/
theorem weight_latticeCurl (r : Scale) {h : Fin 3 → RealTest} (hh : Compact h) (i : Fin 3) :
    weight r (latticeCurl r h) (compact_latticeCurl hh r) i =
      increment (faceTable r (i+1) (h (i+1)) (hh _)) (i+2) -
        increment (faceTable r (i+2) (h (i+2)) (hh _)) (i+1) := by
  have h1 : i + 2 + 1 = i := by fin_cases i <;> rfl
  have h2 : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
  have h3 : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have h4 : i + 1 + 2 = i := by fin_cases i <;> rfl
  ext x
  rw [Finsupp.sub_apply, increment_apply, increment_apply, weight_apply]
  simp only [faceTable_apply, samplePoint_sub_single, h1, h2, h3, h4, latticeCurl, central,
    sub_apply, smul_apply, smul_eq_mul, shiftProbe_apply]
  have hb : bondPoint r i x = samplePoint r x + half r i := rfl
  rw [hb]
  have e1 : samplePoint r x + half r i - -half r (i+1) =
    samplePoint r x + (half r i + half r (i+1)) := by abel
  have e2 : samplePoint r x + half r i - half r (i+1) =
    samplePoint r x - (half r (i+1) + half r (i+1)) + (half r i + half r (i+1)) := by abel
  have e3 : samplePoint r x + half r i - -half r (i+2) =
    samplePoint r x + (half r (i+2) + half r i) := by abel
  have e4 : samplePoint r x + half r i - half r (i+2) =
    samplePoint r x - (half r (i+2) + half r (i+2)) + (half r (i+2) + half r i) := by abel
  rw [e1, e2, e3, e4]
  ring

/-- The lattice curl has no lattice divergence. -/
theorem isConserved_latticeCurl (r : Scale) {h : Fin 3 → RealTest} (hh : Compact h) :
    IsConserved (weight r (latticeCurl r h) (compact_latticeCurl hh r)) := by
  intro k
  have hs (a : Site →₀ ℝ) (l : Fin 3) :
      series (increment a l) k = (wave (Pi.single l 1) k - 1) * series a k := by
    rw [increment, series_sub, series_shift, sub_one_mul]
  rw [Fin.sum_univ_three, weight_latticeCurl r hh 0, weight_latticeCurl r hh 1,
    weight_latticeCurl r hh 2]
  simp only [series_sub, hs]
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse
end
