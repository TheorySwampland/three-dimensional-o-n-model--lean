module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Polynomial

/-! Transport each smoothed magnetic word, including words with
coincident supports, directly from the original lattice heat insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Planar.Recovery
open Critical.Interaction
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Barrier.Compact (Weak StrongOn Retained)
open Thermal.Bond (Vector D P D_pos norm_P probe direction)
open scoped BoundedContinuousFunction

variable {v w : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ} {t : Spacing}
    {F : Thermal.Bond.Test} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open Stress.Shear.Net.Window (Atom radial reflected)

variable {sc : Scales Q Δ} {x : space Q Δ}

theorem Reader.test (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hp : Collision.HasProducts (normalizedLaw Q))
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i)) (ht : s.val ≤ 1)
    (hx : Reader ν hS f h.pos p sc s x) (a : Atom) :
    Tendsto (fun i => response ν (u i) (observation ν hS f Q Δ s a (h.pos i)))
      (p : Filter ℕ) (𝓝 ⟪x,radial (normalizedKernel Q) Δ a.val⟫_ℝ) := by
  obtain ⟨w,hw,hx',_⟩ := hx
  have hi := (reflected_value hp a Δ).measurable (Dual.remote_out (block_inside Q a) Δ)
  rw [← hx' hp a,back_pair sc s w hi]
  exact (hw.strong hν hk h ht hm (polynomial hν hS hf h sc hp s a)).congr fun i =>
    ((observation_far ν hS f Q Δ s a (h.pos i)).pair hν).symm

abbrev Test := Atom →₀ ℝ

def vectorize (Q : FieldLaw 2) (Δ : ℝ) : Test →ₗ[ℝ] space Q Δ :=
  Finsupp.linearCombination ℝ (fun a : Atom => radial (normalizedKernel Q) Δ a.val)

def measure (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest) (Q : FieldLaw 2)
    (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n) : Test →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun a : Atom =>
    response ν n (observation ν hS f Q Δ s a hn))

theorem Reader.measures (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hp : Collision.HasProducts (normalizedLaw Q))
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i)) (ht : s.val ≤ 1)
    (hx : Reader ν hS f h.pos p sc s x) (A : Test) :
    Tendsto (fun i => measure ν hS f Q Δ s (h.pos i) A)
      (p : Filter ℕ) (𝓝 ⟪x,vectorize Q Δ A⟫_ℝ) := by
  simp only [measure,vectorize,Finsupp.linearCombination_apply,Finsupp.sum,
    inner_sum,real_inner_smul_right,smul_eq_mul]
  exact tendsto_finsetSum _ fun a _ => (hx.test hν hS hf h hk hp hm ht a).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
