module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Orbit

/-!
# Ordinary two-point forms on the separated quotient

The displacement is the second center minus the first. With this
choice the positive third axis agrees with the plane form for a
reflected right label.
-/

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

structure Readings (P : System ν z n E) where
  growing : Tendsto n atTop atTop
  twist : Current.BoundedTwist
  H : PointSource.Collection E
  joint : PointSource.Joint ν P.source H

theorem mixed_origin (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (a b : Site) :
    mixed ν X Y a b = mixed ν X Y 0 (b-a) := by
  have h := Transfer.invariant ((Threshold.reflected hν).1.stationary a)
    ((hX.translate 0).mul (hY.translate (b-a))).1
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  change X (QFTInfra.LatticeMaximalCorrelation.translate a σ) * Y (QFTInfra.LatticeMaximalCorrelation.translate b σ) =
    X (QFTInfra.LatticeMaximalCorrelation.translate 0 (QFTInfra.LatticeMaximalCorrelation.translate a σ)) * Y (QFTInfra.LatticeMaximalCorrelation.translate (b-a) (QFTInfra.LatticeMaximalCorrelation.translate a σ))
  have he (u v : Site) : QFTInfra.LatticeMaximalCorrelation.translate v (QFTInfra.LatticeMaximalCorrelation.translate u σ) = QFTInfra.LatticeMaximalCorrelation.translate (u+v) σ := by
    funext j
    simp [QFTInfra.LatticeMaximalCorrelation.translate, add_assoc]
  rw [he, he, add_zero, add_sub_cancel]

theorem position_pair (a : Spacing) (x y : Site) :
    position a (y-x) = position a y - position a x := by
  funext i
  simp [position, mul_sub]

theorem position_origin (a : Spacing) : position a 0 = 0 := by
  funext i
  simp [position]

namespace Readings

variable (R : Readings P)

def entry (v : Point 2) (x y : E) : ℝ := if v = 0 then 0 else R.H 2 ![x,y] ![0,v]

theorem moving {a b : ℕ → Site} (x y : E) (hv : v ≠ 0)
    (hh : Tendsto (fun j => position (mesh (n j)) (b j - a j)) atTop (𝓝 v)) :
    Tendsto (fun j => mixed ν ((P.source x).X j) ((P.source y).X j) (a j) (b j))
      atTop (𝓝 (R.entry v x y)) := by
  have hy : Function.Injective (![0,v] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hv.symm
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ ![0, b j - a j]) atTop
      (𝓝 (![0,v] : Config 2 2)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · change Tendsto (fun j => position (mesh (n j)) 0) atTop (𝓝 0)
      simp only [position_origin]
      exact tendsto_const_nhds
    exact hh
  rw [entry, ite_eq_right hv]
  refine (R.joint.tendsto ![x,y] hy hx).congr fun j => ?_
  rw [mixed_origin P.free ((P.source x).bounded j) ((P.source y).bounded j)]
  simp only [PointSource.reading, Transfer.productWord, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mixed]
  rfl

theorem origin {b : ℕ → Site} (x y : E) (hv : v ≠ 0)
    (hb : Tendsto (fun j => position (mesh (n j)) (b j)) atTop (𝓝 v)) :
    Tendsto (fun j => mixed ν ((P.source x).X j) ((P.source y).X j) 0 (b j))
      atTop (𝓝 (R.entry v x y)) := by
  refine R.moving x y hv ?_
  simpa only [sub_zero] using hb

include R in
theorem sampling (v : Point 2) :
    Tendsto (fun j => position (mesh (n j)) (Stencil.site (mesh (n j)) v)) atTop (𝓝 v) :=
  tendsto_pi_nhds.mp (Compact.representatives (mesh_vanishing.comp R.growing) ![v]) 0

theorem sample (x y : E) (hv : v ≠ 0) :
    Tendsto (fun j => mixed ν ((P.source x).X j) ((P.source y).X j) 0
      (Stencil.site (mesh (n j)) v)) atTop (𝓝 (R.entry v x y)) :=
  R.origin x y hv (R.sampling v)

theorem exchange (x y : E) (v : Point 2) : R.entry (-v) x y = R.entry v y x := by
  by_cases hv : v = 0
  · simp [entry, hv]
  have h := R.moving (a := fun j => Stencil.site (mesh (n j)) v) (b := fun _ => 0)
    x y (neg_ne_zero.mpr hv) (by
      simp only [position_pair, position_origin]
      simp only [zero_sub]
      exact (R.sampling v).neg)
  exact tendsto_nhds_unique h ((R.sample y x hv).congr fun j =>
    integral_congr_ae (ae_of_all _ fun σ => mul_comm _ _))

theorem add (v : Point 2) (x y z : E) :
    R.entry v (x+y) z = R.entry v x z + R.entry v y z := by
  by_cases hv : v = 0
  · simp [entry, hv]
  refine tendsto_nhds_unique (R.sample (x+y) z hv) (((R.sample x z hv).add
    (R.sample y z hv)).congr fun j => ?_)
  rw [P.add]
  simp only [mixed, Pi.add_apply, add_mul]
  exact (integral_add (((((P.source x).bounded j).translate _).mul
    (((P.source z).bounded j).translate _)).integrable ν)
    (((((P.source y).bounded j).translate _).mul
      (((P.source z).bounded j).translate _)).integrable ν)).symm

theorem smul (v : Point 2) (a : ℝ) (x y : E) :
    R.entry v (a • x) y = a • R.entry v x y := by
  by_cases hv : v = 0
  · simp [entry, hv]
  refine tendsto_nhds_unique (R.sample (a • x) y hv)
    (((R.sample x y hv).const_mul a).congr fun j => ?_)
  rw [P.smul]
  simp only [mixed, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

def pair (v : Point 2) : Form E :=
  LinearMap.mk₂ ℝ (R.entry v) (R.add v) (R.smul v)
    (fun x y z => by rw [← R.exchange, R.add, R.exchange, R.exchange])
    (fun a x y => by rw [← R.exchange, R.smul, R.exchange])

theorem pair_analytic (x y : E) (hv : v ≠ 0) :
    AnalyticAt ℝ (fun w => R.pair w x y) v := by
  have hy : Function.Injective (![0,v] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hv.symm
  have h : AnalyticAt ℝ (fun w : Point 2 => (![0,w] : Config 2 2)) v := by
    refine (analyticAt_pi_iff (f := fun i (w : Point 2) => (![0,w] : Config 2 2) i)).mpr fun i => ?_
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_id
  refine ((R.joint.analytic ![x,y] hy).comp
    (f := fun w : Point 2 => (![0,w] : Config 2 2)) h).congr ?_
  filter_upwards [eventually_ne_nhds hv] with w hw
  change R.H 2 ![x,y] ![0,w] = R.entry w x y
  rw [entry, ite_eq_right hw]

theorem pair_null (hx : x ∈ P.null) (y : E) (v : Point 2) : R.pair v x y = 0 := by
  change R.entry v x y = 0
  by_cases hv : v = 0
  · simp [entry, hv]
  obtain ⟨_, hd⟩ := P.degree y
  have hz : Tendsto (fun j => position (mesh (n j)) 0) atTop (𝓝 0) := by
    simp only [position_origin]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (R.sample x y hv)
    (mixed_zero P.free (wall_of_twist P.free R.twist) R.growing hz (R.sampling v)
      (Ne.symm hv) (P.mem_null.mp hx) hd)

theorem pair_project (v : Point 2) (x y : E) :
    R.pair v (P.project x) y = R.pair v x y := by
  have h := R.pair_null (P.sub_project x) y v
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  exact h.symm

theorem pair_exchange (v : Point 2) (x y : E) : R.pair (-v) x y = R.pair v y x :=
  R.exchange x y v

theorem pair_project_right (v : Point 2) (x y : E) :
    R.pair v x (P.project y) = R.pair v x y := by
  rw [← R.pair_exchange, R.pair_project, R.pair_exchange]

def core (v : Point 2) : Form P.carrier :=
  (R.pair v).compl₁₂ P.carrier.subtype P.carrier.subtype

theorem core_exchange (v : Point 2) (x y : P.carrier) :
    R.core (-v) x y = R.core v y x :=
  R.pair_exchange _ _ _

theorem core_project (v : Point 2) (x y : E) :
    R.core v (P.project x) (P.project y) = R.pair v x y :=
  (R.pair_project _ _ _).trans (R.pair_project_right _ _ _)

theorem core_analytic (x y : P.carrier) (hv : v ≠ 0) :
    AnalyticAt ℝ (fun w => R.core w x y) v :=
  R.pair_analytic x y hv

end Readings

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
