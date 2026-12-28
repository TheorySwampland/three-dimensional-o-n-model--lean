module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Antipodal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Dilation

/-!
# The four spin locations in a fixed-ratio template measurement

At spacing 1/(mR) the exterior antipodal pair is at the fixed physical
locations ±v. The two spins in the face template are at distance √2/m
from the origin. Only this distance changes in the second limit.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2}

/-- The sequential limit also applies along positive integer widths or any
other countably generated vanishing mesh. -/
theorem HasSpinKernelLimit.tendsto {n : ℕ} (h : HasSpinKernelLimit ν z K n)
    {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated] (l : Fin n → Fin 2)
    {y : Config 2 n} (hy : Function.Injective y) {a : ι → Spacing}
    (ha : Tendsto (fun k => (a k).val) F (𝓝 0)) {x : ι → Fin n → Site}
    (hx : Tendsto (fun k => position (a k) ∘ x k) F (𝓝 y)) :
    Tendsto (fun k => (z (a k)).val ^ n * spinMoment ν l (x k)) F (𝓝 (K n l y)) := by
  refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
  exact h l y hy (a ∘ u) (ha.comp hu) (x ∘ u) (hx.comp hu)

namespace Start

theorem mesh_product (m R : ℕ+) :
    ratioMesh (inverseWidth m) R = inverseWidth (m * R) := by
  apply Subtype.ext
  simp [ratioMesh, inverseWidth, mul_comm]

theorem ray_position (m R : ℕ+) (c : Part) :
    position (ratioMesh (inverseWidth m) R) ((m.val * R.val) • ray c) = rayPoint c := by
  rw [mesh_product]
  exact position_inverseWidth (m * R) (ray c)

theorem face_position (t : Spacing) (R : ℕ+) (j : Fin 3) (s : Bool) :
    position (ratioMesh t R) (offset R.val j s) =
      (Real.sqrt 2 * t.val) • faceDirection j s := by
  rw [position_offset]
  have hr : (R.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.pos.ne'
  simp only [ratioMesh, mul_assoc, inv_mul_cancel₀ hr, mul_one]

theorem quartet_distinct {c : Part} {h : ℝ} (hh : 0 < h) (hs : h < radius (rayPoint c))
    (j : Fin 3) (s : Bool) :
    Function.Injective ![h • faceDirection j s, -(h • faceDirection j s), rayPoint c, -rayPoint c] := by
  refine Shear.distinct (smul_ne_zero hh.ne' (faceDirection_ne_zero j s))
    (rayPoint_ne_zero c) ?_
  rw [Geometry.radius_smul hh.le, faceDirection_unit, mul_one]
  exact hs.ne

theorem pair_positions (m R : ℕ+) (c : Part) :
    let x := (m.val * R.val) • ray c
    position (ratioMesh (inverseWidth m) R) ∘ ![x, -x] = ![rayPoint c, -rayPoint c] := by
  dsimp only
  funext i
  fin_cases i
  · exact ray_position m R c
  · exact (position_neg_site _ _).trans (congrArg Neg.neg (ray_position m R c))

theorem quartet_positions (m R : ℕ+) (c : Part) (j : Fin 3) (s : Bool) :
    let x := (m.val * R.val) • ray c
    let u := offset R.val j s
    let v := (Real.sqrt 2 * (inverseWidth m).val) • faceDirection j s
    position (ratioMesh (inverseWidth m) R) ∘ ![u, -u, x, -x] =
      ![v, -v, rayPoint c, -rayPoint c] := by
  dsimp only
  funext i
  fin_cases i
  · exact face_position _ R j s
  · exact (position_neg_site _ _).trans (congrArg Neg.neg (face_position _ R j s))
  · exact ray_position m R c
  · exact (position_neg_site _ _).trans (congrArg Neg.neg (ray_position m R c))

theorem pair_limit (h : HasSpinKernelLimit ν z K 2) (m : ℕ+) (c : Part) :
    Tendsto (fun R : ℕ+ =>
      let a := ratioMesh (inverseWidth m) R
      let x := (m.val * R.val) • ray c
      (z a).val ^ 2 * ∫ σ, (σ x).val 0 * (σ (-x)).val 0 ∂ν.toMeasure)
      atTop (𝓝 (K 2 ![0, 0] ![rayPoint c, -rayPoint c])) := by
  have ht := h.tendsto ![0, 0] (rayPoint_pair_injective c)
    (a := ratioMesh (inverseWidth m)) (ratioMesh_vanishing (inverseWidth m))
    (x := fun R => ![(m.val * R.val) • ray c, -((m.val * R.val) • ray c)])
    (tendsto_const_nhds.congr fun R => (pair_positions m R c).symm)
  exact ht.congr fun R => by
    dsimp only [spinMoment]
    simp only [Fin.prod_univ_two]
    rfl

theorem quartet_limit (h : HasSpinKernelLimit ν z K 4) (m : ℕ+) (c : Part)
    (hs : Real.sqrt 2 * (inverseWidth m).val < radius (rayPoint c))
    (j : Fin 3) (s : Bool) (i : Fin 2) :
    Tendsto (fun R : ℕ+ =>
      let a := ratioMesh (inverseWidth m) R
      let x := (m.val * R.val) • ray c
      let u := offset R.val j s
      (z a).val ^ 4 * spinMoment ν ![i, i, 0, 0] ![u, -u, x, -x]) atTop
      (𝓝 (let v := (Real.sqrt 2 * (inverseWidth m).val) • faceDirection j s
        K 4 ![i, i, 0, 0] ![v, -v, rayPoint c, -rayPoint c])) := by
  have hp : 0 < Real.sqrt 2 * (inverseWidth m).val :=
    mul_pos (by positivity) (inverseWidth m).property
  exact h.tendsto ![i, i, 0, 0] (quartet_distinct hp hs j s)
    (a := ratioMesh (inverseWidth m)) (ratioMesh_vanishing (inverseWidth m))
    (x := fun R => ![offset R.val j s, -(offset R.val j s),
      (m.val * R.val) • ray c, -((m.val * R.val) • ray c)])
    (tendsto_const_nhds.congr fun R => (quartet_positions m R c j s).symm)

end Start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
