module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Packets

/-! A fourth moment of the single Gibbs prediction suffices for
visibility in the reflected space. No ordinary moment of the
unprojected tensor is assumed uniform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Rotation (chart_injective mirrorPair)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Plate.Lattice (negative square polynomial)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}

open Plate.Lattice (square_split polynomial_negative square_sub_project_eq)
open Forecast (domain prediction)
open Contact (project patch)

variable {η c C D L : ℝ} {X : ℕ → Table} {F : Entries}

private theorem domain_layer {s : Spacing} (hs : s.val ≤ 1/16) :
    neighborhood (domain s) ⊆ Forecast.layer (lens s) (3/2) := by
  have he : Infrared.Moving.scaledMesh Forecast.size s = lens s := by
    apply Subtype.ext
    rw [Forecast.mesh,lens_val]
  rw [← he]
  exact Forecast.domain_inside hs

theorem preserve {s : Spacing} {W G : Ω → ℝ} (d : Length.Band)
    (hn : ∀ x ∈ neighborhood (patch s 1 (axisPoint (-1))), x 0 < 0)
    (hw : Contact.ScalarTest (domain s) W) (hG : negative G) :
    square d (behind s W-G) = square d (behind s (prediction d s W)-G) := by
  have hp : ∀ x ∈ neighborhood (move (origin s) (domain s)), x 0 < 0 := by
    simpa only [domain,origin,patch,one_smul] using hn
  have hz : project d (move (origin s) (domain s)) (behind s W) = behind s (prediction d s W) :=
    funext fun σ => Contact.project_transport d _ hw.continuous σ
  rw [← hz]
  exact square_sub_project_eq d hp (hw.transport _).continuous (hw.transport _).support hG

theorem predictable (h : Realization S b a z Q) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hX : Samples b a z X F D) (i j : Fin 3)
    (hL : ∀ᶠ k in atTop, (∫ σ, prediction (b k) (a k) (X k i j) σ ^ 4
      ∂(XY.freeState (b k)).toMeasure) ≤ L^4) :
    Predictable b a z (fun k => behind (a k) (X k i j)) := by
  classical
  have hn := (hX.unit_bound h.fine i j).mono fun _ ht => ht.1
  obtain ⟨B⟩ := Reflection.of_family hS (Q := Q) ⟨b,a,z,h⟩
  refine ⟨hn,Plate.Lattice.measured.finite_visible (hX.unit_measured h.fine i j) h hS B hn ?_⟩
  intro ε hε
  have he : 0 < ε/4 := by positivity
  let V k := prediction (b k) (a k) (X k i j)
  have hv : ∀ᶠ k in atTop, Continuous (V k) ∧
      DependsOn (V k) (Forecast.layer (lens (a k)) (3/2) : Set Site) ∧
      (∫ σ, (V k σ)^4 ∂(XY.freeState (b k)).toMeasure) ≤ L^4 := by
    filter_upwards [hL,hX.tests,Tendsto.eventually_le_const
      (show (0:ℝ) < 1/16 by norm_num) h.fine] with k hk htest ha
    have hw := htest i j
    exact ⟨Contact.project_continuous _ _ hw.continuous,
      (Contact.project_depends _ _ hw.continuous hw.support).mono
        (Finset.coe_subset.mpr (domain_layer ha)),hk⟩
  obtain ⟨u,Y,hy⟩ := narrow h hS hg hη hc hC
  obtain ⟨hr,hk⟩ := regular hy hS hg hη hc hC
  obtain ⟨A,ha⟩ := forecast_close hS hy hg hη hc hC hv he
  let e := Fintype.equivFin ↥A
  let W (p : ↥A) k := behind (a k)
    (Forecast.evaluate hS (lens (a k)) (gain u (z k)) p.val)
  have hp (p : ↥A) : Predictable b a z (W p) := expansion h hS hy hg hη hc hC hr hk p.val
  choose q hq using fun p => (hp p).fit _ he
  refine ⟨_,q ∘ e.symm,?_⟩
  have hneg (p : ↥A) : ∀ᶠ k in atTop, negative (polynomial (a k) (z k) (q p)) :=
    polynomial_negative z _ h.fine
  have hall := eventually_all.mpr fun p => ((hp p).side.and (hneg p)).and (hq p)
  filter_upwards [ha,hall,hn,hX.tests,Contact.negative_patch h.fine] with k h₁ h₂ h₃ h₄ h₅
  obtain ⟨p,hp',he'⟩ := h₁
  let r : ↥A := ⟨p,hp'⟩
  refine ⟨e r,?_⟩
  rw [Function.comp_apply,e.symm_apply_apply]
  obtain ⟨⟨hw,hz⟩,hd⟩ := h₂ r
  have hg' := (square_split (b k) h₃ hw hz)
  rw [preserve _ h₅ (h₄ i j) hw] at hg'
  exact hg'.trans (by linarith only [hd,show square (b k) (behind (a k) (V k) - W r k) ≤
    ε/4 from he'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Rule

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

variable {S : LatticeFamily} {K : Set (FieldLaw 2)} {D η c C : ℝ} (d : Rule S K D)

def Fourth : Prop :=
  ∀ (x : K) (b : ℕ → Length.Band) (a z : ℕ → Spacing), Realization S b a z x →
    ∀ i j, ∃ L : ℝ, ∀ᶠ k in atTop,
      (∫ σ, Forecast.prediction (b k) (a k) (d.table (b k) (a k) (z k) i j) σ ^ 4
        ∂(XY.freeState (b k)).toMeasure) ≤ L^4

theorem visible (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hd : d.Fourth) : d.Visible := by
  intro x b a z h i j
  obtain ⟨L,hL⟩ := hd x b a z h i j
  exact (Root.Visible.predictable h hS hg hη hc hC (d.samples x x.property _ _ _ h) i j hL).fit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Rule
end
