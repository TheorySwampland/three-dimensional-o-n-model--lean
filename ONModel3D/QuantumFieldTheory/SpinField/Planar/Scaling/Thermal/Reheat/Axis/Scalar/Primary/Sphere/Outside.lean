module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Diagonal.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read.Limit

/-! Read the mixed kernel of an ordinary local magnetic observation
on separated exterior windows and then at exterior points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress.Insertion.Radial (Word vector state external)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net (localSpace)
open Stress.Shear.Net.Window (Exterior raw interior_of_valid exterior_inner)
open Stress.Shear.Positive (Magnetic outside)
open Stress.Geometry
open Stress.Insertion.Radial (size inv_twice vector_eq_state)
open Infrared.Moving (Chart)
open FirstZero.Ball (integrate integrate_limit_open eventually_separate)
open Collision.Split (bump bump_at)
open Planar.Recovery.Layer.Match.Sphere (unit place_unit)
open scoped InnerProductSpace Topology

def exterior (n : ℕ) := {y : Config 2 n | Function.Injective y ∧ ∀ i, 1 < radius (y i)}

theorem open_exterior (n : ℕ) : IsOpen (exterior n) := by
  have ho : IsOpen {y : Config 2 n | ∀ i, 1 < radius (y i)} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (Stress.Geometry.continuous_radius.comp (continuous_apply _))
  exact (Stress.Fixed.Construction.isOpen_injective_config _).inter ho

variable {K : Kernel 2} {μ : FieldLaw 2} {Δ : ℝ} {n : ℕ}
    {x : Config 2 n}

theorem continuous_outside (h : Chart μ K Δ) (l : Fin n → Fin 2) :
    ContinuousOn (outside K Δ l) (exterior n) := by
  intro x hx
  have hg := (external l hx.1 hx.2).good
  have hI : ContinuousAt (fun y : Config 2 n => inversion ∘ y) x := by
    refine continuousAt_pi.mpr fun i => ?_
    have hne := Stress.Insertion.Radial.exterior_ne hx.2 i
    exact (UniqueCFT.Kelvin.inv_smooth hne).continuousAt.comp
      (f := fun z : Config 2 n => z i) (continuous_apply i).continuousAt
  have hp := (Stress.Insertion.Radial.scale_smooth hg Δ Finset.univ).continuousAt.comp hI
  have hq := (Stress.Insertion.Radial.state_smooth h.conformal l hg).continuousAt.comp hI
  exact (hp.smul hq).continuousWithinAt

theorem bump_exterior (hx : x ∈ exterior n) (l : Fin n → Fin 2) :
    ∀ᶠ j in atTop, Exterior ⟨n,l,fun i => bump (x i) j⟩ := by
  have ho : ∀ᶠ j in atTop, ∀ i, ∀ y ∈ tsupport ⇑(bump (x i) j), 1 < radius y := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨d,hd,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (Stress.Geometry.continuous_radius.continuousAt.eventually_const_lt (hx.2 i))
    filter_upwards [Rotation.radius_tendsto.eventually_le_const hd] with j hj
    exact fun _ hy => hh (closure_minimal ((bump_at (x i) j).mono hj).support
      Metric.isClosed_closedBall hy)
  have hs := eventually_separate (F := fun j i => bump (x i) j) hx.1
    Rotation.radius_tendsto (fun j i => bump_at (x i) j)
  filter_upwards [ho,hs] with j hj hs'
  exact ⟨fun i => (bump_at (x i) j).hasCompactSupport,hj,hs'⟩


theorem measured (h : Chart μ K Δ) (P : localSpace μ 0 unit.val) {a : Block}
    (ha : Exterior a) :
    ⟪(P : Stress.Shear.Net.Space μ),raw h.regular.products a⟫_ℝ =
      integrate (fun y => ⟪h.contract P,outside K Δ a.l y⟫_ℝ) a.f := by
  have he := h.cross P ⟨a.invert Δ,interior_of_valid (ha.valid Δ)⟩
  change ⟪P.val,raw h.regular.products (((a.invert Δ).invert Δ).place Δ unit 0)⟫_ℝ =
    ⟪h.contract P,Stress.Shear.Net.Window.radial K Δ (a.invert Δ)⟫_ℝ at he
  have hp : a.place Δ unit 0 = a := by
    have he : Stress.Multiple.Expansion.Window.placeTest Δ unit 0 ∘ a.f = a.f :=
      funext fun _ => place_unit _ _
    simp only [Block.place,Block.map,he]
  rw [Block.invert_twice ha.good Δ,hp,exterior_inner h.conformal _ ha] at he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards with y
  exact mul_comm _ _

structure Local (μ : FieldLaw 2) (A : ScalarEntries) : Prop where
  continuous : ∀ {n : ℕ} (l : Fin n → Fin 2),
    ContinuousOn (fun y => A n l y 0) (exterior n)
  observation : ∃ (hm : Collision.HasProducts μ) (P : localSpace μ 0 unit.val),
    ∀ a : Block, Exterior a →
      ⟪P.val,raw hm a⟫_ℝ = integrate (fun y => (Real.sqrt 2)^a.n * A a.n a.l y 0) a.f

theorem Local.reads {A : ScalarEntries} (d : Local μ A) (h : Chart μ K Δ) :
    ∃ v : Magnetic K Δ, Reads A v := by
  obtain ⟨_,P,hP⟩ := d.observation
  refine ⟨h.contract P,fun a => ?_⟩
  have hx : a.outer ∈ exterior a.length := ⟨a.outer_distinct,a.outside⟩
  let f := fun j i => bump (a.outer i) j
  have hc : ContinuousOn (fun y => ⟪h.contract P,outside K Δ a.label y⟫_ℝ)
      (exterior a.length) :=
    continuousOn_const.inner (continuous_outside h _)
  have hL := integrate_limit_open (F := f) (open_exterior _) hc hx Rotation.radius_tendsto
    (fun j i => bump_at _ _)
  have hR := integrate_limit_open (F := f) (open_exterior _)
    ((continuousOn_const (c := (Real.sqrt 2)^a.length)).mul (d.continuous a.label))
    hx Rotation.radius_tendsto (fun j i => bump_at _ _)
  have he := tendsto_nhds_unique_of_eventuallyEq hL hR
    ((bump_exterior hx a.label).mono fun j hj => (measured h P hj).symm.trans (hP _ hj))
  have hinv : inversion ∘ a.outer = a.point := funext fun i => inv_twice (a.point i)
  have hword : outside K Δ a.label a.outer =
      a.scale Δ • vector (Stress.magneticExtension K) Δ a := by
    change size Δ (inversion ∘ a.outer) •
      state (Stress.magneticExtension K) Δ a.label (inversion ∘ a.outer) = _
    rw [hinv, vector_eq_state]
    rfl
  rw [hword,real_inner_smul_right] at he
  exact (eq_div_iff (a.scale_pos Δ).ne').mpr ((mul_comm _ _).trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere
end
