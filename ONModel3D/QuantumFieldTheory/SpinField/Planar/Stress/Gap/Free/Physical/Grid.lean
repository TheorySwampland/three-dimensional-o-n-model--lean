module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Geometry

/-! # Reflection across the bisector of the two fixed points -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Tower.Charge.Magnetic.Mirror
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

def flip (x : Point 2) : Point 2 := Function.update x 2 (1 - x 2)

@[simp] theorem flip_last (x : Point 2) : flip x 2 = 1-x 2 := Function.update_self ..

theorem flip_involutive : Function.Involutive flip := by
  intro x
  funext i
  by_cases h : i = 2
  · subst i
    simp
  simp [flip,h]

theorem flip_zero : flip 0 = axis 2 := by
  funext i
  by_cases h : i = 2
  · subst i
    simp [axis]
  simp [flip,axis,h]

theorem smooth_flip : ContDiff ℝ ∞ flip := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases h : i = 2
  · subst i
    simp only [flip_last]
    exact contDiff_const.sub (contDiff_apply ℝ _ _)
  simp only [flip,Function.update_of_ne h]
  exact contDiff_apply ℝ _ _

structure Row (ι : Type) where
  count : ℕ
  letter : Fin count → ι
  center : Config 2 count
  distinct : Function.Injective center
  below : ∀ i, center i 2 < 1/2

theorem joint (a b : Row ι) :
    Function.Injective (Fin.append a.center (flip ∘ b.center)) := by
  refine Fin.append_injective_iff.mpr ⟨a.distinct,flip_involutive.injective.comp b.distinct,?_⟩
  intro i j he
  have hh := congrFun he 2
  simp only [Function.comp_apply,flip_last] at hh
  linarith only [hh,a.below i,b.below j]

def gram (H : PointSource.Collection ι) (θ : ι → ι) (a b : Row ι) : ℝ :=
  H (a.count+b.count) (Fin.append a.letter (θ ∘ b.letter))
    (Fin.append a.center (flip ∘ b.center))

def height (N : ℕ) := ⌊(1/2:ℝ) * N⌋₊

theorem height_limit (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => (mesh (n j)).val * height (n j)) atTop (𝓝 (1/2:ℝ)) :=
  PointSource.fraction_limit hn (by norm_num)

theorem above_limit (hn : Tendsto n atTop atTop) (y : Config 2 m) :
    Tendsto (fun j => position (mesh (n j)) ∘
      (axisReflection 2 (2 * height (n j)) ∘ Grid.sites y (n j))) atTop
      (𝓝 (flip ∘ y)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a => ?_
  have hi := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Grid.sites_limit hn y) i) a
  by_cases ha : a = 2
  · subst a
    have h := ((height_limit hn).const_mul 2).sub hi
    rw [show 2 * (1/2:ℝ) = 1 by norm_num] at h
    refine h.congr fun j => ?_
    simp only [Function.comp_apply,position,axisReflection,Function.update_self,Int.cast_sub,
      Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    ring
  simpa only [Function.comp_apply,flip,Function.update_of_ne ha,position,axisReflection] using hi

theorem translated (t : ℤ) (x : Site) (ξ : SpinConfiguration 2) :
    QFTInfra.LatticeMaximalCorrelation.translate (axisReflection 2 t x) ξ ∘ axisReflection 2 0 =
      QFTInfra.LatticeMaximalCorrelation.translate x (ξ ∘ axisReflection 2 t) := by
  funext v
  change ξ (axisReflection 2 t x + axisReflection 2 0 v) = ξ (axisReflection 2 t (x+v))
  apply congrArg ξ
  funext i
  by_cases hi : i = 2
  · subst i
    simp [axisReflection]
    ring
  simp [axisReflection,hi]

def sample (Y : ι → PointSource n) (a : Row ι) := Grid.sample Y a.letter a.center

theorem form_limit (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hθ : ∀ i j, (Y (θ i)).X j = Tower.flip ((Y i).X j)) (a b : Row ι) :
    Tendsto (fun j => Tower.form ν (height (n j)) (sample Y a j) (sample Y b j)) atTop
      (𝓝 (gram H θ a b)) := by
  refine (Grid.joint hj a.letter (θ ∘ b.letter) (joint a b)
    (Grid.sites_limit hn a.center) (above_limit hn b.center)).congr fun j => ?_
  simp only [sample,Tower.form,pairing,Grid.sample,Transfer.group,
    Function.comp_apply,hθ,Tower.flip,translated]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
