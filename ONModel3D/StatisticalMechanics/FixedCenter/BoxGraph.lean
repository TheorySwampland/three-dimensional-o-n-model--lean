module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Torus
public import ONModel3D.StatisticalMechanics.FiniteVolume
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior
public import Mathlib.MeasureTheory.Measure.Tilted

/-! The fixed axial boundary of os/vector/endpoint.md, line 77 and
center-plane/twoblock.md, lines 15–36. Each crossing bond contributes
one nonnegative field at its unique interior endpoint. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory
open scoped InnerProductSpace
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
open PhaseDiagram.XY.Current (internalBonds outsideBonds internalSplit mem_internal)

variable {N : ℕ+} {A : Finset (Fin N)} {i j : Fin N} {Ω : Finset Site} {β q : ℝ}

private def start (e : ↥(internalBonds Ω)) : ↥Ω :=
  ⟨e.val.1, (mem_internal.mp e.property).1⟩

private def stop (e : ↥(internalBonds Ω)) : ↥Ω :=
  ⟨target e.val, (mem_internal.mp e.property).2⟩

private def anchor (e : ↥(outsideBonds Ω Ω)) : ↥Ω :=
  if hx : e.val.1 ∈ Ω then ⟨e.val.1, hx⟩
  else ⟨target e.val, (mem_incident.mp (Finset.mem_sdiff.mp e.property).1).resolve_left hx⟩

private def boundaryField (β q : ℝ) (a : ↥Ω) : ℝ :=
  ∑ e : ↥(outsideBonds Ω Ω), if anchor e = a then β * q else 0

private theorem sum_boundaryField (β q : ℝ) (f : ↥Ω → ℝ) :
    (∑ a, boundaryField β q a * f a) =
      ∑ e : ↥(outsideBonds Ω Ω), β * q * f (anchor e) := by
  simp only [boundaryField, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem crossing_inner (i : Fin N) (q : ℝ) (η : Pattern N Ω)
    (e : ↥(outsideBonds Ω Ω)) :
    let s := field Ω (fun _ => q • EuclideanSpace.single i (1 : ℝ)) η
    ⟪s e.val.1, s (target e.val)⟫_ℝ = q * (η (anchor e)).val i := by
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp e.property
  by_cases hx : e.val.1 ∈ Ω
  · have hy : target e.val ∉ Ω := fun hy => hn (mem_internal.mpr ⟨hx, hy⟩)
    simp only [field, anchor, dite_eq_left hx, dite_eq_right hy]
    rw [real_inner_comm, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  · have hy := (mem_incident.mp he).resolve_left hx
    simp only [field, anchor, dite_eq_right hx, dite_eq_left hy]
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]

private theorem weight_split (i : Fin N) (β q : ℝ) (η : Pattern N Ω) :
    weight β Ω (fun _ => q • EuclideanSpace.single i (1 : ℝ)) η =
      Real.exp ((∑ e : ↥(internalBonds Ω), β * ⟪(η (start e)).val, (η (stop e)).val⟫_ℝ) +
        ∑ a, boundaryField β q a * (η a).val i) := by
  let s := field Ω (fun _ => q • EuclideanSpace.single i (1 : ℝ)) η
  change Real.exp (β * ∑ e ∈ incidentBonds Ω, ⟪s e.1, s (target e)⟫_ℝ) = _
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp (internalSplit (Finset.Subset.refl Ω)),
    Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, sum_boundaryField]
  refine congrArg Real.exp (congrArg₂ (· + ·) (Finset.sum_congr rfl ?_)
    (Finset.sum_congr rfl ?_))
  · intro e _
    change β * ⟪s e.val.1, s (target e.val)⟫_ℝ = _
    obtain ⟨hx, hy⟩ := mem_internal.mp e.property
    simp only [s, field, dite_eq_left hx, dite_eq_left hy, start, stop]
  · intro e _
    change β * ⟪s e.val.1, s (target e.val)⟫_ℝ = _
    rw [mul_assoc, ← crossing_inner i q η e]

variable (D : Radial.Split A i j) (Ω : Finset Site) {h : ↥Ω → ℝ}

private def boxGraph (hβ : 0 ≤ β) (hq : 0 ≤ q) (hh : 0 ≤ h) :
    Radial.Graph ↥Ω ↥(internalBonds Ω) where
  x := start
  y := stop
  J _ := β
  K _ := β
  h a := boundaryField β q a + h a
  g _ := 0
  hJ _ := hβ
  hK _ := hβ
  hh a := add_nonneg (Finset.sum_nonneg fun _ _ => ite_nonneg (mul_nonneg hβ hq) le_rfl) (hh a)
  hg _ := le_rfl

private theorem boltzmann_eq (hβ : 0 ≤ β) (hq : 0 ≤ q) (hh : 0 ≤ h) (η : Pattern N Ω) :
    (boxGraph Ω hβ hq hh).boltzmann (D.coord ∘ η) =
      weight β Ω (fun _ => q • EuclideanSpace.single i (1 : ℝ)) η *
        Real.exp (∑ a, h a * (η a).val i) := by
  rw [weight_split, ← Real.exp_add]
  simp only [Radial.Graph.boltzmann, boxGraph, Radial.left, Radial.right, Radial.spin,
    Function.comp_apply, D.left, D.right, D.fst, zero_mul, add_zero, ← mul_add,
    Radial.proj_add_compl, add_mul, Finset.sum_add_distrib, add_assoc]

theorem box_density (hβ : 0 ≤ β) (hq : 0 ≤ q) (hh : 0 ≤ h) :
    ∃ (G : Radial.Graph ↥Ω ↥(internalBonds Ω)) (C : ℝ),
      Radial.Density D G
        ((patternLaw β Ω (fun _ => q • EuclideanSpace.single i (1 : ℝ))).toMeasure.tilted
          (fun η => ∑ a, h a * (η a).val i)) 1 C := by
  let b : Site → SpinSpace N := fun _ => q • EuclideanSpace.single i (1 : ℝ)
  let V (η : Pattern N Ω) := ∑ a, h a * (η a).val i
  let Z := ∫ η, Real.exp (V η) ∂(patternLaw β Ω b).toMeasure
  have hv : Continuous V := continuous_finsetSum _ fun a _ =>
    ((EuclideanSpace.proj i).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply a))).const_mul _
  have hz : 0 < Z := integral_exp_pos (hv.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  refine ⟨boxGraph Ω hβ hq hh, ((∫ η, weight β Ω b η ∂reference N Ω) * Z)⁻¹,
    inv_pos.mpr (mul_pos (partition_pos _ _ _) hz), ?_⟩
  intro H _
  simp only [Pi.one_apply, one_mul, integral_tilted, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  rw [integral_patternLaw, finiteExpectation]
  dsimp only
  rw [div_div, ← div_eq_inv_mul]
  refine congrArg (· / _) (integral_congr_ae (Filter.Eventually.of_forall fun η => ?_))
  simp only [boltzmann_eq]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
