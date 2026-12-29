module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Orbit

/-! Real magnetic multipliers outside an open hole act on the entire physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal


open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open scoped Topology

open UniqueCFT.Entropy
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback)
open Magnetic (op op_self)
open Hole (Reading)
open Recovery.Plane.Embedding (j j_vacuum)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Separation.Transfer (Square)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)

include hS ha hl hn he

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "H" => Hilbert hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

open Recovery.Plane.Contact (planePosition)
open Metric

theorem exterior {Y : Set ℂ} (hY : IsOpen Y) (hy : Y.Nonempty) {b : ℕ → Reading}
    (hstay : ∀ᶠ i in U, ∀ k ∈ (b i).s, planePosition (a i) k.1 ∉ Y)
    {f : Field 2 → ℝ} (hf : Measurable[zeroRecord] f) (bf : ∀ φ, |f φ| ≤ 1)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - f (G ξ))^2 ∂ρ) U (𝓝 0)) :
    Reduces P D₀ (op V b) := by
  obtain ⟨z,hz⟩ := hy
  obtain ⟨d,hd,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hY.mem_nhds hz)
  let C := ball z d
  have hc := Physical.cyclic hν hS ha hl hn hu hW ht he C isOpen_ball (nonempty_ball.mpr hd)
  have haway : ∀ᶠ i in U, ∀ k ∈ (b i).s, planePosition (a i) k.1 ∉ C :=
    hstay.mono fun i hi k hk hin => hi k hk (hsub (ball_subset_closedBall hin))
  have hr := remote hν hW τ he isOpen_ball isBounded_ball haway
  have hj := j_vacuum r hν hS ha hl hn hu v₀ ht he
  have hs := action_along r hν hS ha hl hn hu v₀ ht he b f hf bf hlim (vacuum μ)
  rw [hj] at hs
  have hcy : Dense {y : H | ∃ A ∈ N C, y = A Ω} := by
    intro y
    refine closure_mono ?_ (hc y)
    rintro _ ⟨A,rfl⟩
    exact ⟨A.val,A.property,rfl⟩
  refine Reduces.of_vacuum hcy (op_self V b) hr ?_ hs ?_
  · rw [← Magnetic.op_multiply]
    apply remote hν hW τ he isOpen_ball isBounded_ball
    filter_upwards [haway] with i hi k hk
    exact hi k (by simpa only [Magnetic.multiply,Finset.union_self] using hk)
  refine Orbit.mem_of_approximation (C := 1) hc hr ?_
  intro ε hε
  have hi := Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  obtain ⟨D,g,c,hD,_,_,hg,bg,hdist,hfit,hg'⟩ :=
    Scaling.Recovery.Plane.Arm.Exhaust.exterior r hν hS ha hl hn hu hi he
      hY (isCompact_closedBall _ _) hsub hf bf hε b hstay hlim
  obtain ⟨hmem,hact⟩ := lift r hν hS ha hl hn hu hW ht he hD
    (fun i k hk => (hfit i k hk).1) hg bg hg'
  have hremote := remote hν hW τ he (Y := C) isOpen_ball isBounded_ball (b := c)
    (.of_forall fun i k hk h => (hfit i k hk).2 (ball_subset_closedBall h))
  refine ⟨_,hmem,hremote,norm_le hν hW τ c,?_⟩
  have hvec := hact (vacuum μ)
  rw [hj] at hvec
  rw [pullback_vector hs,hvec,← dist_eq_norm,(J).isometry.dist_eq,distance]
  exact hdist

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal
end
