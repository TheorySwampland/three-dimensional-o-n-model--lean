module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Main

/-! The six-face comparison at a single radius extends to two arbitrary
nonnegative profiles, to every smaller coupling, and to finite volumes
with holes. No uniform bound on the standard cylinders is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open NonGaussian
open Stress.Fixed.Construction.WallGate

variable {Ω S T : Finset Site} {β C : ℝ} {f g : ↥Ω → ℝ}

theorem latticeCross_of_uniform (h : Angle.UniformCross Ω S T C)
    (hd : ∀ x ∈ S, x ∉ T) (hβ : 0 ≤ β) (hχ : β ≤ betaChi)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hs : ∀ x : ↥Ω, x.val ∉ S → f x = 0) (ht : ∀ x : ↥Ω, x.val ∉ T → g x = 0) :
    latticeCross Ω β f g ≤ C := by
  let M := ∑ x, (f x + g x)
  have hn (x) (_ : x ∈ (Finset.univ : Finset ↥Ω)) : 0 ≤ f x + g x := add_nonneg (hf x) (hg x)
  have hM : 0 ≤ M := Finset.sum_nonneg hn
  have hu (x : ↥Ω) : f x + g x ≤ M + 1 :=
    (Finset.single_le_sum hn (Finset.mem_univ x)).trans (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (h (M + 1) (by positivity))
  refine Angle.cross_mono _ _ (fun _ => hβ) (fun _ => hχ) hf hg ?_ ?_
    (Angle.supported_disjoint _ hd)
  · intro x
    by_cases hx : x.val ∈ S
    · exact ((le_add_of_nonneg_right (hg x)).trans (hu x)).trans_eq (ite_eq_left hx).symm
    · exact le_of_eq ((hs x hx).trans (ite_eq_right hx).symm)
  · intro x
    by_cases hx : x.val ∈ T
    · exact ((le_add_of_nonneg_left (hf x)).trans (hu x)).trans_eq (ite_eq_left hx).symm
    · exact le_of_eq ((ht x hx).trans (ite_eq_right hx).symm)

theorem annulus (R : ℕ) (hR : 2 ≤ R) (c : Site) (Ω S T : Finset Site)
    (hs : ∀ x ∈ S, x - c ∈ box R) (ht : ∀ x ∈ T, x - c ∉ box (4 * R)) :
    Angle.UniformCross Ω S T (6 * standardCurvature R) := by
  have hu : Angle.UniformCross (box (4 * R)) (box R) (Angle.front (4 * R))
      (standardCurvature R) := Angle.latticeCross_front hR
  exact Angle.uniformCross_exterior (by omega : 1 ≤ R)
    (Angle.uniformCross_wall (by omega) hu) c Ω S T hs ht

theorem latticeCross_le_at (R : ℕ) (hR : 2 ≤ R) (c : Site) (hβ : 0 ≤ β) (hχ : β ≤ betaChi)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hs : ∀ x : ↥Ω, x.val - c ∉ box R → f x = 0)
    (ht : ∀ x : ↥Ω, x.val - c ∈ box (4 * R) → g x = 0) :
    latticeCross Ω β f g ≤ 6 * standardCurvature R := by
  let T := Ω \ Angle.cube c (4 * R)
  have hd : ∀ x ∈ Angle.cube c R, x ∉ T := fun x hx hxt =>
    (Finset.mem_sdiff.mp hxt).2 (Angle.mem_cube.mpr
      (Angle.box_le_box (by omega : R ≤ 4 * R) (Angle.mem_cube.mp hx)))
  have hu := annulus R hR c Ω (Angle.cube c R) T (fun _ hx => Angle.mem_cube.mp hx)
    (fun _ hx h => (Finset.mem_sdiff.mp hx).2 (Angle.mem_cube.mpr h))
  refine latticeCross_of_uniform hu hd hβ hχ hf hg
    (fun x hx => hs x (fun hm => hx (Angle.mem_cube.mpr hm))) ?_
  intro x hx
  refine ht x (by_contra fun hn => hx (Finset.mem_sdiff.mpr ⟨x.property, ?_⟩))
  exact fun h => hn (Angle.mem_cube.mp h)

theorem latticeCross_le (R : ℕ) (hR : 2 ≤ R) (hβ : 0 ≤ β) (hχ : β ≤ betaChi)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hs : ∀ x : ↥Ω, x.val ∉ box R → f x = 0)
    (ht : ∀ x : ↥Ω, x.val ∈ box (4 * R) → g x = 0) :
    latticeCross Ω β f g ≤ 6 * standardCurvature R :=
  latticeCross_le_at R hR 0 hβ hχ hf hg (by simpa using hs) (by simpa using ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
