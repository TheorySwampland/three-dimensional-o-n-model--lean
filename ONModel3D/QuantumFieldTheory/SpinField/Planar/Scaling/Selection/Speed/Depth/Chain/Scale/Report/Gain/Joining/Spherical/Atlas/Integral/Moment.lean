module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Integral.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component

/-! Compact magnetic moments in independent local charts.
Each leg is transported in its own frame and its own volume unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point)
open Filter MeasureTheory Set
open scoped Topology Classical

namespace Integral

variable {D E : Set (Point 2)} {T S : Point 2 → Point 2} {w v : Point 2 → ℝ}

variable {n : ℕ} {U : Fin n → Set (Point 2)}
  {φ : Fin n → Point 2 → Point 2} {r : Fin n → Point 2 → ℝ}
  (h : ∀ i, Valid (U i) (φ i) (r i))

open Critical
open Critical.Interaction (Kernel)

structure Leg (Δ : ℝ) (D : Set (Point 2)) (T : Point 2 → Point 2) (w : Point 2 → ℝ)
    (a : Fin 2) (f : RealTest) (g : SpinTest 2) : Prop where
  valid : Valid D T w
  domain : MeasurableSet D
  compact : HasCompactSupport ⇑g
  source : Function.support ⇑f ⊆ D
  support : Function.support ⇑g ⊆ T '' D
  point : ∀ x ∈ D, g (T x) = (w x)^(Δ-3) • componentTest (N := 2) a f x

variable {Δ : ℝ} {a : Fin 2} {f : RealTest} {g : SpinTest 2}

theorem Leg.project (p : Leg Δ D T w a f g) (x : Point 2) (hx : x ∈ D) :
    projectTest (N := 2) a g (T x) = (w x)^(Δ-3) * f x := by
  change g (T x) a = _
  rw [p.point _ hx]
  change w x ^ (Δ-3) * (f x * (EuclideanSpace.single a (1:ℝ)) a) = _
  simp [EuclideanSpace.single]

theorem Leg.component (p : Leg Δ D T w a f g) :
    componentTest (N := 2) a (projectTest (N := 2) a g) = g := by
  apply SchwartzMap.ext
  intro y
  change projectTest (N := 2) a g y • EuclideanSpace.single a (1:ℝ) = g y
  by_cases hy : y ∈ T '' D
  · obtain ⟨x,hx,rfl⟩ := hy
    rw [p.project _ hx,p.point _ hx,mul_smul]
    rfl
  have hh : g y = 0 := not_ne_iff.mp fun h => hy (p.support h)
  change g y a • EuclideanSpace.single a (1:ℝ) = g y
  rw [hh]
  change (0 : ℝ) • _ = _
  exact zero_smul ℝ _

theorem Leg.scalar_support (p : Leg Δ D T w a f g) :
    Function.support ⇑(projectTest (N := 2) a g) ⊆ T '' D := by
  intro y hy
  refine p.support (show g y ≠ 0 from fun he => hy ?_)
  change g y a = 0
  rw [he]
  rfl

theorem moment {μ : FieldLaw 2} {K : Kernel 2} (hμ : RepresentsCompactMoments μ K)
    {c : Fin n → Fin 2} {b : Fin n → RealTest} {z : Fin n → SpinTest 2}
    (p : ∀ i, Leg Δ (U i) (φ i) (r i) (c i) (b i) (z i)) :
    let F := fun x : Config n => K n c (send φ x) * ∏ i, (r i (x i))^Δ * b i (x i)
    Integrable F volume ∧ mixedMoment μ z = ∫ x, F x := by
  let t i := projectTest (N := 2) (c i) (z i)
  obtain ⟨hi,hq⟩ := hμ n c t (fun i => hasCompactSupport_projectTest (p i).compact _)
  have he : (fun i => componentTest (N := 2) (c i) (t i)) = z :=
    funext fun i => (p i).component
  rw [he] at hq
  exact ⟨transform_integrable (fun i => (p i).valid) (fun i => (p i).domain)
      (fun i => (p i).source) (fun i => (p i).project) _ hi,
    hq.trans (transform (fun i => (p i).valid) (fun i => (p i).domain)
      (fun i => (p i).source) (fun i => (p i).scalar_support)
      (fun i => (p i).project) _)⟩

end Integral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
