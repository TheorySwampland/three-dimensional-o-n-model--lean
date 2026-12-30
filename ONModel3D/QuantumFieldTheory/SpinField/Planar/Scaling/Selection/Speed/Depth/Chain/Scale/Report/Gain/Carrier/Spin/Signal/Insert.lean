module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Matrix
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Uniform

/-! The letter input and the centered radial column have matching
low observations, up to the nonzero scale of one block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Critical Stress NonGaussian Reference
open Equator.Rigid (normalizedLaw normalizedKernel)
open Selection.Network.Height.Window (readings)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen average_mem mem_eigen)
open Selection.Meet.Reading (Hilbert)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Shear.Positive (vacuum)
open Stress.Insertion.Radial (Lowest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recursion.Hop (evenColumn evenMode evenMode_eigen evenMode_lowest bandModes cell)
open LocalTest (regular)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {m : ℕ} {Δ p : ℝ} (v : Model Q Δ m A) {R c : Spacing}
    (hm : 8 ≤ width m) (hc : c.val ≤ R.val)
    {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ (low Q Δ p)) (F : I → readings (chamber 0 c))

local notation "V" => vacuum (normalizedKernel Q) Δ

def initial : (I → ℝ) →ₗ[ℝ] Hilbert v.q :=
  (Pi.basisFun ℝ I).constr ℝ fun j =>
    conditional v (block v.system hc hm (centered v.system hc (F j)))

theorem initial_single (j : I) :
    initial v hm hc F (Pi.single j 1) =
      conditional v (block v.system hc hm (centered v.system hc (F j))) := by
  unfold initial
  exact (Pi.basisFun ℝ I).constr_basis ℝ _ j

theorem initial_mem
    (h : ∀ j : I, initial v hm hc F (Pi.single j 1) ∈ symmetricSubspace v)
    (x : (I → ℝ)) : initial v hm hc F x ∈ symmetricSubspace v := by
  rw [span_basis (initial v hm hc F) x]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h j)

local notation "f" => evenColumn v.system v.orthogonal V (wallMap v.system e hc F)
local notation "b" => e.toBasis.equivFunL
def inputColumn : (I → ℝ) →L[ℝ] space Q Δ :=
  ContinuousLinearMap.comp f e.toBasis.equivFunL.symm.toContinuousLinearMap

local notation "f₀" => inputColumn v hc e F

theorem inputColumn_eq : f₀ = ContinuousLinearMap.comp f e.toBasis.equivFunL.symm.toContinuousLinearMap :=
  rfl

theorem initial_observation {d : ℝ} {w : space Q Δ} (o : Low.Observation v d w)
    (hw : Lowest w) (h : ∀ x, initial v hm hc F x ∈ symmetricSubspace v) (i : I) :
    Observes o (initial v hm hc F (Pi.single i 1))
      ((Recursion.Hop.cell m).val^d * innerSL ℝ w (f₀ (Pi.single i 1))) := by
  have hb : (b).symm (Pi.single i 1) = e i := _root_.Basis.equivFun_symm_single e.toBasis i
  rw [show f₀ (Pi.single i 1) = f (e i) from congrArg f hb,innerSL_apply_apply,real_inner_comm]
  obtain ⟨X,_,hX⟩ := h (Pi.single i 1)
  change X.val = _ at hX
  refine ⟨X,hX,?_⟩
  let G := block v.system hc hm (centered v.system hc (F i))
  have hr : Reports (normalizedLaw Q) v.W X.val G.val := by
    rw [hX,initial_single]
    exact reports_conditional v G
  rw [Reports.read o hr (wallLocal (R := unit) le_rfl G),show unit.val^d = 1 from Real.one_rpow d,
    one_mul,← wall_apply v.system (R := unit) le_rfl G]
  unfold G
  rw [block_read hc hm _ o hw,centered_read v.system v.orthogonal e F hc]

theorem initial_observes {d : ℝ} {w : space Q Δ} (o : Low.Observation v d w)
    (hw : Lowest w) (h : ∀ x, initial v hm hc F x ∈ symmetricSubspace v) (x : (I → ℝ)) :
    Observes o (initial v hm hc F x) ((Recursion.Hop.cell m).val^d * innerSL ℝ w (f₀ x)) := by
  have hu := Observes.sum (fun i => (initial_observation v hm hc e F o hw h i).smul (x i)) univ
  rw [span_basis (initial v hm hc F) x,show f₀ x = ∑ i, x i • f₀ (Pi.single i 1) from
    span_basis (f₀).toLinearMap x,map_sum,mul_sum]
  simp only [map_smul,smul_eq_mul]
  simpa only [mul_left_comm ((Recursion.Hop.cell m).val^d)] using hu

omit [Fintype I] in
private theorem correspondence (he : Low.Outer v)
    (U : (I → ℝ) →ₗ[ℝ] Hilbert v.q) (T : (I → ℝ) →L[ℝ] space Q Δ)
    (h : ∀ {d : ℝ} {w : space Q Δ}, ∀ o : Low.Observation v d w, Lowest w → ∀ x,
      Observes o (U x) ((Recursion.Hop.cell m).val^d * innerSL ℝ w (T x)))
    {ν : Collision.State} (a : Annulus.Symmetry.Physical.Sample ν (normalizedKernel Q))
    (hΔ : 1/2 < Δ) :
    Corresponds v U T (fun i => innerSL ℝ (evenMode v.system v.orthogonal i))
      (fun i => (width m:ℝ)^(3-(bandModes v.system).degree i)) := by
  intro i
  let d := (bandModes v.system).degree i
  let z := evenMode v.system v.orthogonal i
  have hd : d ≤ 3 := ((bandModes v.system).range i).2
  have hz : z ∈ fixedEigen v.system v.orthogonal d := Submodule.mem_inf.mpr
    ⟨mem_eigen.mpr (evenMode_eigen v.system v.orthogonal i),average_mem v.system v.orthogonal _⟩
  have hl := evenMode_lowest v.system v.orthogonal a hΔ i
  obtain ⟨o⟩ := he.observe hd hz
  have hread := h (d := d) (w := z) o hl
  have heq : (width m:ℝ)^(3-d) = Low.Observation.factor m d := by
    rw [Low.Observation.factor,Real.rpow_sub (zero_lt_two.trans v.wide),Real.rpow_ofNat,
      div_eq_inv_mul]
  refine ⟨d,z,o,(Recursion.Hop.cell m).val^d,
    (Real.rpow_pos_of_pos (Recursion.Hop.cell m).property d).ne',hd,hz,hl,heq,?_⟩
  exact hread

theorem corresponds (he : Low.Outer v) (h : ∀ x, initial v hm hc F x ∈ symmetricSubspace v)
    {ν : Collision.State} (a : Annulus.Symmetry.Physical.Sample ν (normalizedKernel Q))
    (hΔ : 1/2 < Δ) :
    Corresponds v (initial v hm hc F) f₀ (fun i => innerSL ℝ (evenMode v.system v.orthogonal i))
      (fun i => (width m:ℝ)^(3-(bandModes v.system).degree i)) :=
  by
    refine correspondence v he (initial v hm hc F) f₀ ?_ a hΔ
    intro d z o ho
    exact initial_observes v hm hc e F o ho h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
