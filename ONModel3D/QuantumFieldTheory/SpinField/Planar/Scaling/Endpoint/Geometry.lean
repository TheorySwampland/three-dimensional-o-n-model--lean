module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Cut
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Mirror
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Graph

/-! Oriented site reflections in the six outer faces of a cube. A bond
may touch a mirror plane but cannot cross it with both endpoints off
the plane. The finite regions contain the cube and all its neighbors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Geometry

open Filter NonGaussian Bridge Bridge.Prediction
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open StatisticalMechanics.Directional (adjacent mem_adjacent)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

/-- Use negative height for the half-space containing the origin,
including when reflecting in a face with negative coordinate. -/
def siteFold (R : ℕ) (e : Side) : Position.Fold Site where
  mirror := mirror R e
  level x := if e.2 then x e.1 - level 0 R e else level 0 R e - x e.1
  involutive := by
    rw [mirror, ← Normal.axis_mirror]
    exact Normal.mirror_involutive _ _
  flip x := by
    simp only [mirror, axisReflection, Function.update_self]
    split <;> omega
  fixed x hx := by
    have he : x e.1 = level 0 R e := by split at hx <;> omega
    rw [mirror, axisReflection, show 2 * level 0 R e - x e.1 = x e.1 by omega,
      Function.update_eq_self]

theorem common_side (R : ℕ) (e : Side) (x : Site) (i : Fin 3) :
    (siteFold R e).commonSide x (x + Pi.single i 1) := by
  simp only [Position.Fold.commonSide, siteFold, Pi.add_apply, Pi.single_apply]
  split_ifs <;> omega

theorem lattice (R : ℕ) (e : Side) : (siteFold R e).Lattice where
  step x i := by
    have hs := (NonGaussian.Charge.lattice_axis e.1 (2 * level 0 R e)).step x i
    simp only [NonGaussian.Charge.latticeFold, Normal.axis_mirror] at hs
    exact hs
  cross x i := .inl (common_side R e x i)

variable {R n : ℕ} {e : Side} {x y : Site}

theorem near_site (e : Side) (hx : x ∈ box R) : Fold.near (siteFold R e) x := by
  have h := (Pressure.box_mem_iff _ _).mp hx e.1
  simp only [Fold.near, siteFold, level, Pi.zero_apply, zero_add]
  split <;> omega

theorem face_level (hy : y ∈ face 0 R e) : (siteFold R e).level y = 0 := by
  simp only [siteFold, (face_mem.mp hy).2, sub_self, ite_self]

theorem fixed_face (hy : y ∈ face 0 R e) : mirror R e y = y :=
  (siteFold R e).fixed y (face_level hy)

private theorem adjacent_succ (hx : x ∈ box R) (hy : y ∈ adjacent x) : y ∈ box (R + 1) := by
  obtain ⟨i, rfl | rfl⟩ := mem_adjacent.mp hy
  · exact (Pressure.step_mem_box_succ hx i).1
  · exact (Pressure.step_mem_box_succ hx i).2

theorem near_or_fixed (e : Side) (hx : x ∈ box R) (hy : y ∈ adjacent x) :
    Fold.near (siteFold R e) y ∨ (siteFold R e).level y = 0 := by
  have h := (Pressure.box_mem_iff _ _).mp (adjacent_succ hx hy) e.1
  simp only [Fold.near, siteFold, level, Pi.zero_apply, zero_add]
  split <;> omega

/-- Reflection permutes the unoriented internal bonds. This gives the
same identity for any symmetric edge observable. -/
private theorem symmetric_restrict (F : Position.Fold Site) (hL : F.Lattice)
    (hside : ∀ x i, F.commonSide x (x + Pi.single i 1)) {Λ : Finset Site}
    (h : ∀ x ∈ Λ, F.mirror x ∈ Λ) {β : ℝ} (hβ : 0 ≤ β) :
    Fold.Symmetric (F.restrict h) (freeGraph hβ Λ) where
  side a := hside a.val.1 a.val.2
  reflect K hK := by
    choose reflect hr using F.mirror_bond h hL
    have hr' (a) : s((reflect a).val.1, target (reflect a).val) =
        Sym2.map F.mirror s(a.val.1, target a.val) := hr a
    have hr2 : Function.Involutive reflect := by
      intro a
      apply Subtype.ext
      apply Scalar.symEdge_injective
      dsimp only
      rw [hr', hr', Sym2.map_mk, Sym2.map_mk, F.involutive _, F.involutive _]
    refine Fintype.sum_bijective reflect hr2.bijective _ _ fun a => ?_
    let g := freeGraph hβ Λ
    let T := (F.restrict h).mirror
    change β * K (T (g.left a)) (T (g.right a)) =
      β * K (g.left (reflect a)) (g.right (reflect a))
    rcases Sym2.eq_iff.mp (hr a) with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [show g.left (reflect a) = T (g.left a) from Subtype.ext hs,
        show g.right (reflect a) = T (g.right a) from Subtype.ext ht]
    · rw [show g.left (reflect a) = T (g.right a) from Subtype.ext hs,
        show g.right (reflect a) = T (g.left a) from Subtype.ext ht, hK]

theorem symmetric_region (R : ℕ) (e : Side) (r : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Fold.Symmetric ((siteFold R e).restrict ((siteFold R e).region_closed r))
      (freeGraph hβ ((siteFold R e).region r)) :=
  symmetric_restrict _ (lattice R e) (common_side R e) _ hβ

/-- Start the exhaustion at radius R+1 so that no observable on the
cube or its nearest neighbors ever requires an extension. -/
def volume (R : ℕ) (e : Side) (n : ℕ) : Finset Site :=
  (siteFold R e).region (n + (R + 1))

def fold (R : ℕ) (e : Side) (n : ℕ) : Position.Fold ↥(volume R e n) :=
  (siteFold R e).restrict ((siteFold R e).region_closed (n + (R + 1)))

theorem covers (R : ℕ) (e : Side) (s : Finset Site) : ∀ᶠ n in atTop, s ⊆ volume R e n :=
  (tendsto_add_atTop_nat (R + 1)).eventually ((siteFold R e).covers s)

theorem symmetric (R : ℕ) (e : Side) (n : ℕ) :
    Fold.Symmetric (fold R e n) (freeGraph NonGaussian.Threshold.betaChi_pos.le (volume R e n)) :=
  symmetric_region R e _ _

theorem subset_succ (R : ℕ) (e : Side) (n : ℕ) : box (R + 1) ⊆ volume R e n := by
  have hm : Monotone box := monotone_nat_of_le_succ Pressure.box_succ
  exact (hm (Nat.le_add_left _ n)).trans Finset.subset_union_left

theorem subset (R : ℕ) (e : Side) (n : ℕ) : box R ⊆ volume R e n :=
  (Pressure.box_succ R).trans (subset_succ R e n)

theorem adjacent_mem (e : Side) (n : ℕ) (hx : x ∈ box R) (hy : y ∈ adjacent x) :
    y ∈ volume R e n :=
  subset_succ R e n (adjacent_succ hx hy)

theorem mirror_val (i : ↥(volume R e n)) : ((fold R e n).mirror i).val = mirror R e i.val := rfl

variable {i : ↥(volume R e n)}

theorem near_box (hi : i.val ∈ box R) : Fold.near (fold R e n) i := near_site e hi

theorem not_near_face (hi : i.val ∈ face 0 R e) : ¬Fold.near (fold R e n) i :=
  not_lt.mpr (face_level hi).ge

theorem fixed_of_adjacent (hi : i.val ∈ adjacent x) (hx : x ∈ box R)
    (hn : ¬Fold.near (fold R e n) i) : (fold R e n).mirror i = i :=
  (fold R e n).fixed i ((near_or_fixed e hx hi).resolve_left hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Geometry
end
