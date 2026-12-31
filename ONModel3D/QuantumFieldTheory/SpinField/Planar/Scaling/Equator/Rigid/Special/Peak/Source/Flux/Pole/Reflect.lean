module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Box
import Mathlib.Tactic.Ring

/-! The second plane reading, reflected in time, is a priced
box whose center is twice as far from the origin as the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Stress.Fixed Stress.Fixed.Construction
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (Priced)
open Thermal.Exclusion.Delete.Exterior (time_order)
open Peak.Wall.Width (Reading)
open Insertion (axisSite axisPoint)
open Radial.Forecast (Experiment)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Radial.Forecast.Experiment u P H) {p : ℕ → ℕ} {R v B : ℝ} {Y : ℕ → Observable}
    (hR : 0 < R) (hv : 0 < v) (hp : Tendsto (fun i => (p i : ℝ)/E.N i) u (𝓝 v))
    (hprice : Priced ↑u p Y B)

def flip (Y : Observable) : Observable := fun σ =>
  Y (σ ∘ signedPermutation (Equiv.refl _) (Stress.direction ∘ fun i => decide (i ≠ 2)))

theorem flip_depends {W : Observable} {q : ℕ} (h : DependsOn W (box q : Set Site)) :
    DependsOn (flip W) (box q : Set Site) :=
  fun _ _ he => h fun _ hx => he _ (signedPermutation_mem_box _ _ hx)

theorem flip_scalar {W : Observable} (h : IsScalarProbe W) : IsScalarProbe (flip W) := by
  obtain ⟨n,hn⟩ := h.supported
  refine ⟨h.bounded.reindex _,⟨n,flip_depends hn⟩,?_⟩
  intro O σ τ he
  exact h.orthogonal O _ _ fun _ => he _

theorem track (hR : 0 < R) :
    Tendsto (fun i => Stress.position (E.mesh.spacing i) (axisSite (E.cut R i)))
      u (𝓝 (axisPoint R)) := by
  have h := (E.cut_scale hR).mono_left E.setup.large
  have he : axisPoint R = (2*R) • QFTInfra.CFT.axis 2 := by
    funext k
    by_cases hk : k = 2
    · subst k
      simp [axisPoint,QFTInfra.CFT.axis]
    simp [axisPoint,QFTInfra.CFT.axis,hk]
  rw [he]
  refine ((h.const_mul 2).smul_const (QFTInfra.CFT.axis 2)).congr' ?_
  · filter_upwards with i
    funext k
    by_cases hk : k = 2
    · subst k
      simp [Stress.position,axisSite,QFTInfra.CFT.axis]
      ring
    simp [Stress.position,axisSite,QFTInfra.CFT.axis,hk]

def reflect : Box u E.mesh.spacing where
  point := axisPoint R
  size := v
  bound := B
  radius := p
  center i := axisSite (E.cut R i)
  read i := flip (Y i)
  tracks := track E hR
  scale := E.scaled_count hp
  steps := by
    have h : Tendsto (fun i => ((1 : ℕ) : ℝ)/E.N i) u (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp E.planes.top)
    exact (time_order E.planes.top (p := fun _ => 1) h hp hv).1
  price := by
    filter_upwards [hprice] with i hi
    refine ⟨hi.1.reindex _,flip_depends hi.2.1,?_⟩
    exact (prediction_signedPermutation (Y i) (p i) (Equiv.refl _) (fun j => decide (j ≠ 2))).trans_le
      hi.2.2

theorem reflect_scalar (hY : ∀ᶠ i in u, IsScalarProbe (Y i)) :
    ∀ᶠ i in u, IsScalarProbe ((reflect E hR hv hp hprice).placed i) :=
  hY.mono fun _ hi => Gap.Infinity.shift_scalar _ (flip_scalar hi)

theorem reflect_placed (i : ℕ) (σ : SpinConfiguration 2) :
    (reflect E hR hv hp hprice).placed i σ =
      Y i (σ ∘ axisReflection 2 (2 * (E.cut R i : ℤ))) := by
  refine congrArg (Y i) (funext fun x => congrArg σ (funext fun j => ?_))
  by_cases hj : j = 2
  · subst j
    simp [axisReflection,signedPermutation,Stress.direction,reflect,axisSite,sub_eq_add_neg]
  simp [axisReflection,signedPermutation,Stress.direction,reflect,axisSite,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
