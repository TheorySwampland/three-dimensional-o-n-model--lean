module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Basic

/-! # Signed permutations of separated pairs and the reference mirror -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

variable {P : System ν z n E} {x y : E} {v w : Point 2}

open Grading

theorem Motion.index_add (g : Motion) (x y : Site) :
    g.index (x+y) = g.index x + g.index y := by
  funext i
  simp [Motion.index, signedPermutation, mul_add]

theorem Motion.mixed_eq (g : Motion) (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (b : Site) :
    mixed ν (fun σ => X (σ ∘ g.index)) (fun σ => Y (σ ∘ g.index)) 0 (g.index b) =
      mixed ν X Y 0 b := by
  have h := integral_signedPermutation (Threshold.reflected hν).1.cubic g.1 g.2
    ((hX.translate 0).mul (hY.translate b)).1
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  have he (a : Site) :
      QFTInfra.LatticeMaximalCorrelation.translate (g.index a) σ ∘ g.index =
      QFTInfra.LatticeMaximalCorrelation.translate a (σ ∘ g.index) := by
    funext y
    exact congrArg σ (g.index_add a y).symm
  have he₀ : QFTInfra.LatticeMaximalCorrelation.translate 0 σ ∘ g.index =
      QFTInfra.LatticeMaximalCorrelation.translate 0 (σ ∘ g.index) := by
    funext y
    simp [QFTInfra.LatticeMaximalCorrelation.translate]
  exact congrArg₂ (· * ·) (congrArg X he₀) (congrArg Y (he b))

def Motion.coord (i : Fin 3) : Motion :=
  (Equiv.refl _, fun j => decide (j ≠ i))

def Motion.face : Motion := (Equiv.swap 0 1, ![false,false,true])

def Motion.swap (i : Fin 3) : Motion := (Equiv.swap i 2, fun _ => true)

theorem Motion.coord_index (i : Fin 3) : (Motion.coord i).index = axisReflection i 0 := by
  funext x j
  by_cases h : j = i
  · subst j
    simp [Motion.index, Motion.coord, signedPermutation, direction, axisReflection]
  simp [Motion.index, Motion.coord, signedPermutation, direction, axisReflection, h]

theorem Motion.face_index : Motion.face.index =
    QFTInfra.Lattice.MaximalCorrelation.diagonalReflection 0 1 1 0 := by
  funext x i
  fin_cases i <;> norm_num [Motion.index, Motion.face, signedPermutation, direction,
    Equiv.swap_apply_def, QFTInfra.Lattice.MaximalCorrelation.diagonalReflection]

namespace Readings

variable (R : Readings P) (A : Symmetry P)

theorem pair_motion (g : Motion) (v : Point 2) (x y : E) :
    R.pair (g.loc v) (A.act g x) (A.act g y) = R.pair v x y := by
  by_cases hv : v = 0
  · change R.entry (g.loc v) _ _ = R.entry v _ _
    simp [entry, hv]
  have he : g.loc v ≠ 0 := (map_ne_zero_iff _ g.loc.injective).mpr hv
  have hh : Tendsto (fun j => position (mesh (n j)) (g.index (Stencil.site (mesh (n j)) v)))
      atTop (𝓝 (g.loc v)) := by
    simp only [g.location]
    exact (g.loc.continuous.tendsto v).comp (R.sampling v)
  refine tendsto_nhds_unique (R.origin (A.act g x) (A.act g y) he hh)
    ((R.sample x y hv).congr fun j => ?_)
  rw [A.value, A.value]
  exact (g.mixed_eq P.free ((P.source x).bounded j) ((P.source y).bounded j) _).symm

theorem core_motion (g : Motion) (v : Point 2) (x y : P.carrier) :
    R.core (g.loc v) (A.rotate g x) (A.rotate g y) = R.core v x y :=
  (R.core_project _ (A.act g x) (A.act g y)).trans (R.pair_motion A g v _ _)

theorem pair_axis (hu : 0 < u) (x y : E) :
    R.pair (u • axis 2) x (A.act (Motion.coord 2) y) = P.plane u x y := by
  have hm := P.plane_mirror (half_pos hu) x y
  have hv : PointSource.image (u/2) = u • axis 2 := by
    rw [PointSource.image, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hm
  rw [← hv]
  refine tendsto_nhds_unique (R.origin x (A.act (Motion.coord 2) y)
    (PointSource.image_ne (half_pos hu)) (twice_limit R.growing (half_pos hu))) ?_
  rw [A.value]
  have he : (Motion.coord 2).act (P.source y).X = (reflected (P.source y)).X := by
    funext j σ
    rw [Motion.act_apply, Motion.coord_index]
    rfl
  rw [he]
  exact hm

theorem core_axis (hu : 0 < u) (x y : P.carrier) :
    R.core (u • axis 2) x (A.rotate (Motion.coord 2) y) = P.quotient.plane u x y :=
  (R.pair_project_right _ x (A.act (Motion.coord 2) y)).trans (R.pair_axis A hu x y)

end Readings

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
