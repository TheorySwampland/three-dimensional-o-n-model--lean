module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Stable

/-! Read both legs of an order-preserving operator from a single
ambient lift. Complex operators also preserve membership after
taking their real parts on each lattice plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert nested nested_le realize)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Dilation.Reality
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk.Cone (Realizes Acts)
open Positive.Disk.Split (Carries)
open ContinuousLinearMap (adjoint)
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {t : ℕ → ℝ} {ht : Tendsto t U atTop}

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => plane hν (nested_le U hW) ht
local notation "J" => realize hν (nested_le U hW) ht
local notation "V" => nested U W

variable {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) ht} {X : Ultra.operators Wave.Layer}

theorem coordinates_real (w : H) :
    (Θ).act ((1/2 : ℂ) • (w + (Θ).act w)) = (1/2 : ℂ) • (w + (Θ).act w) := by
  rw [map_smulₛₗ,map_add,(Θ).twice,add_comm,map_div₀,map_one,map_ofNat]

theorem Coordinates.carries (c : Coordinates (P := P) hν hW ht F j)
    (ho : ∀ y, (Θ).act y = y → ∃ x, j x = y)
    (he : ∀ a, ∃ b, Ultra.operator V X (J a) = J b) :
    Carries F (fun i x => reduction hν W X i x) := by
  rintro v ⟨x,hx⟩
  obtain ⟨w,hw⟩ := he (j x)
  obtain ⟨y,hy⟩ := ho _ (coordinates_real (hW := hW) w)
  exact ⟨y,c.reduces hw hy hx⟩

theorem realizes_congr {v w : ℕ → State} {x : P.E}
    (hv : Realizes F v x) (he : ∀ᶠ i in U, v i = w i) : Realizes F w x :=
  Filter.Tendsto.congr' (he.mono fun _ hi => by rw [hi]) hv

variable [CompleteSpace P.E] {A : P.E →L[ℝ] P.E}

theorem Coordinates.acts (c : Coordinates (P := P) hν hW ht F j)
    (hf : ∀ x, Ultra.operator V X (J (j x)) = J (j (A x)))
    (hb : ∀ x, Ultra.operator V (Recover.dagger X) (J (j x)) = J (j (adjoint A x)))
    (hp : ∀ x ∈ P.positive, A x ∈ P.positive) :
    Acts F (reduction hν W X) A := by
  refine ⟨fun _ x => c.applies (hf x),?_,hp⟩
  intro v x hx
  simp only [reduction_adjoint]
  exact c.applies (hb x) hx

theorem acts_congr {Y Z : ℕ → State →L[ℝ] State}
    (ha : Acts F Y A) (he : ∀ᶠ i in U, Y i = Z i) : Acts F Z A :=
  ⟨fun v x hv => realizes_congr (ha.forward v x hv) (he.mono fun _ hi => by rw [hi]),
    fun v x hv => realizes_congr (ha.back v x hv) (he.mono fun _ hi => by rw [hi]),ha.cone⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
