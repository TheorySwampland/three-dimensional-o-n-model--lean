module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Strong

/-! One collection of columns gives both the separating reference
and the strong projection on every physical input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert nested nested_le realize)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Dilation.Reality
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk.Cone (Realizes Member)
open Positive.Disk.Split (Mask Column actual norm_actual)
open Planar.Recovery.Plane.Arm.Product.Reset (reset reset_norm reset_self)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {t : ℕ → ℝ} {ht : Tendsto t U atTop}

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => plane hν (nested_le U hW) ht
local notation "J" => realize hν (nested_le U hW) ht
local notation "V" => nested U W

variable {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) ht} {a : ℕ → Critical.Spacing}
    {X Z : Set ℂ} {v : ℕ → State} {x : P.E}

open Positive.Disk.Split (Carries)
open Positive.Disk.Cone (Separates)

variable {d : ℕ → ℕ} {S : ∀ i, Mask (d i)} {hd : ∀ i, 1 ≤ d i}

structure Witness (F : Frame P (U : Filter ℕ)) (hd : ∀ i, 1 ≤ d i) (u : ∀ i, Column (S i)) : Prop where
  nonnegative : ∀ i, (u i).Nonneg
  carries : Carries F (fun i v => actual (hd i) (u i).project v)
  reference : ∃ r, Separates P r ∧ Realizes F (fun i => (u i).reference (hd i)) r

variable [TopologicalSpace.SeparableSpace (Hilbert hν (nested_le U hW) ht)]

theorem witness (hu : (U : Filter ℕ) ≤ atTop) (c : Coordinates (P := P) hν hW ht F j)
    (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j)
    (hp : ∀ x ∈ P.positive, j x ∈ Thermal.Dose.Transport.Physical.upper hν hW ht)
    {o : P.E} (ho : j o = Plane.origin hν (nested_le U hW) ht) (hz : Disjoint X Z)
    (hr : ∀ w, ∃ u, Ultra.operator V (reset a X Z hz) (J w) = J u)
    {y : H} (hy : J y = Ultra.operator V (reset a X Z hz) (J (j o)))
    (hs : ∀ w ∈ Thermal.Dose.Transport.Physical.upper hν hW ht, (⟪y,w⟫_ℂ).re = 0 → w = 0)
    (h : Candidates U W S hd (reduction hν W (reset a X Z hz))) :
    ∃ u : ∀ i, Column (S i), Witness F hd u ∧
      ∀ x v, Realizes F v x → Ultra.operator V (reset a X Z hz) (J (j x)) = J (j x) →
        Realizes F (fun i => actual (hd i) (u i).project (v i)) x := by
  obtain ⟨u,hn,hlim⟩ := choose_columns hu c hj hz hr h
  refine ⟨u,⟨hn,?_,?_⟩,fun x v hv he => close (c.applies he hv) (hlim v ⟨x,hv⟩)⟩
  · intro v hv
    obtain ⟨w,hw⟩ := c.carries hj.onto hr v hv
    exact ⟨w,close hw (hlim v hv)⟩
  obtain ⟨r,rfl⟩ := hj.onto _ (reset_fixed (hW := hW) (hj.fixed o) hy.symm)
  have hv := c.vacuum ho
  refine ⟨r,fun z hz' he => ?_,close (c.applies hy.symm hv) (hlim _ ⟨o,hv⟩)⟩
  have hzero : j z = 0 := by
    apply hs _ (hp z hz')
    rw [Lift.complex_inner hj,Complex.ofReal_re,real_inner_comm,he]
  exact norm_eq_zero.mp (by rw [← hj.norm,hzero,norm_zero])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection
end
