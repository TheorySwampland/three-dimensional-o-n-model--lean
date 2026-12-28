module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Read

/-! Write the eight orientations of the experiment in the same
integration variables. For the central reflection we may interchange
the two instances of the same magnetic color. -/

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

def orient (i : Fin 4) (s : Bool) (v : Points) : Points :=
  if s then ((frame i s).mulVec v.2, (frame i s).mulVec v.1)
  else ((frame i s).mulVec v.1, (frame i s).mulVec v.2)

def route (x : Point 2) (i : Fin 4) (s : Bool) (y : Config 2 2) : Config 2 2 :=
  if s then turnPair x i s ![y 1,y 0] else turnPair x i s y

theorem move_relative (x : Point 2) (i : Fin 4) (s : Bool) (y : Point 2) :
    inversion (move x i s y - x) = (frame i s).mulVec (inversion (y-x)) := by
  rw [move, add_sub_cancel_right, inversion, radius_mulVec (frame_orthogonal i s),
    inversion, mulVec_smul]

theorem relative_route (x : Point 2) (i : Fin 4) (s : Bool) (y : Config 2 2) :
    relative x (route x i s y) = orient i s (relative x y) := by
  cases s <;> simp [relative, route, turnPair, orient, move_relative]

theorem weight_orient (Δ : ℝ) (i : Fin 4) (s : Bool) (v : Points) :
    weight Δ (orient i s v) = weight Δ v := by
  cases s <;> simp [weight, orient, radius_mulVec (frame_orthogonal i _), mul_comm]

theorem integral_swap (F : Config 2 2 → ℝ) :
    (∫ y : Config 2 2, F ![y 1,y 0]) = ∫ y, F y := by
  let H := fun p : Point 2 × Point 2 => F ![p.1,p.2]
  have hh := volume_preserving_finTwoArrow (Point 2)
  have ha := hh.integral_comp' (fun p => H p.swap)
  have hb := hh.integral_comp' H
  change (∫ y : Config 2 2, F ![y 1,y 0]) = _ at ha
  have hc : (fun y : Config 2 2 => F ![y 0,y 1]) = F := by
    funext y
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ha.trans ((integral_prod_swap H).trans (hb.symm.trans ?_))
  exact congrArg (fun f : Config 2 2 → ℝ => ∫ y, f y) hc

theorem integral_route (x : Point 2) (i : Fin 4) (s : Bool) (F : Config 2 2 → ℝ) :
    (∫ y, F (route x i s y)) = ∫ y, F y := by
  cases s
  · exact integral_turn x i false F
  · exact (integral_swap (fun y => F (turnPair x i true y))).trans (integral_turn _ _ _ _)

theorem probe_swap (hm : HasProducts μ) (f g : RealTest) (a : Fin 2) :
    probe hm g f a = probe hm f g a := by
  apply Lp.ext
  filter_upwards [Law.product_ae hm ![componentTest a g,componentTest a f],
    Law.product_ae hm ![componentTest a f,componentTest a g]] with ω hg hf
  refine hg.trans (Eq.trans ?_ hf.symm)
  simp [Fin.prod_univ_two, mul_comm]

theorem Far.swap (h : Far x r f g) : Far x r g f :=
  ⟨h.right,h.left,h.apart.symm,h.second,h.first⟩

def first (f g : RealTest) (s : Bool) := if s then g else f

def movedResponse (K : Kernel 2) (Δ : ℝ) (V : Magnetic K Δ) (x : Point 2) (t : ℝ)
    (f g : RealTest) (a : Fin 2) (i : Fin 4) (s : Bool) (y : Config 2 2) : ℝ :=
  mass f g y * (weight Δ (relative x y) * ⟪V,atom K Δ a (orient i s (relative x y)) t⟫)

theorem shifted (K : Kernel 2) (Δ : ℝ) (V : Magnetic K Δ) (x : Point 2) (t : ℝ)
    (f g : RealTest) (a : Fin 2) (i : Fin 4) (s : Bool) (y : Config 2 2) :
    response K Δ V x t (moved x i s (first f g s)) (moved x i s (first g f s)) a
      (route x i s y) = movedResponse K Δ V x t f g a i s y := by
  rw [response, relative_route, weight_orient, movedResponse]
  congr 1
  cases s <;> simp [mass, first, route, turnPair, moved_apply, mul_comm]

open Scaling QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem moved_read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (P : localSpace μ x r.val) (hf : Far x r f g) (i : Fin 4) (s : Bool) (a : Fin 2) :
    ⟪(P : Space μ), probe hm (moved x i s f) (moved x i s g) a⟫ =
      ∫ y, movedResponse K Δ (Window.contraction hν hS h hm x r P) x r.val f g a i s y := by
  have hf' : Far x r (first f g s) (first g f s) := by cases s; exact hf; exact hf.swap
  have hq : probe hm (moved x i s f) (moved x i s g) a =
      probe hm (moved x i s (first f g s)) (moved x i s (first g f s)) a := by
    cases s
    · rfl
    · exact probe_swap _ _ _ _
  rw [hq, probe_read hν hS h hm P (hf'.moved i s), ← integral_route x i s]
  exact integral_congr_ae (Eventually.of_forall fun y => shifted _ _ _ _ _ _ _ _ _ _ y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair
end
