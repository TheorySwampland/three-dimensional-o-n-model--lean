module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Record

/-! Take the weak limit at a fixed fraction of the wall radius, keeping
the original normalization. Its values on exterior cylinders are the
responses of the original heat bond. -/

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
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Barrier.Compact (Weak StrongOn Retained)
open Thermal.Bond (Vector D P D_pos norm_P probe direction)
open scoped BoundedContinuousFunction

variable {v w : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ} {t : Spacing}
    {F : Thermal.Bond.Test} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

local notation "rad" => Thermal.Bond.width

def original (ν : Thermal.Bond.State) (n : ℕ) : Vector ν :=
  (D ν (rad 1 n))⁻¹ • vector ν (Thermal.Unit.U ν 0)

def innerWall (ν : Thermal.Bond.State) (s : Spacing) (n : ℕ) : Vector ν :=
  (D ν (rad 1 n))⁻¹ • P ν (rad (s.val/8) n) 0

theorem innerWall_norm (hν : IsFreeBoundaryState betaChi ν) (s : Spacing) (n : ℕ) :
    ‖innerWall ν s n‖ = D ν (rad (s.val/8) n) / D ν (rad 1 n) := by
  rw [innerWall,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (D_pos hν _)),
    norm_P hν,div_eq_inv_mul _ (D ν (rad 1 n))]

theorem innerWall_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) {n : ℕ} (hn : 0 < n) (hF : Outside (s.val/4) F) :
    ⟪innerWall ν s n,Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ =
      ⟪original ν n,Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ := by
  have ht : 0 < s.val := s.property
  have ho : Outside (s.val/8/4) F := Outer.outside (by linarith) hF
  rw [innerWall,original,real_inner_smul_left,real_inner_smul_left,← predicted_heat,
    Barrier.orthogonal hν hS f hn ho]

theorem direction_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) {n : ℕ} (hn : 0 < n) (hF : Outside (1/4) F) :
    ⟪direction ν (rad 1 n) 0,Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ =
      ⟪original ν n,Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ := by
  rw [direction,original,real_inner_smul_left,real_inner_smul_left,← predicted_heat,
    Barrier.orthogonal hν hS f hn hF]

def Origin (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (hu : ∀ i, 0 < u i) (p : Ultrafilter ℕ) (s : Spacing) (w : Magnetic Q) : Prop :=
  Weak hS f hu p (fun i => innerWall ν s (u i)) w

theorem Origin.pair (h : Origin ν hS f hu p s w)
    (hν : IsFreeBoundaryState betaChi ν) (hF : Outside (s.val/4) F) :
    Tendsto (fun i => ⟪original ν (u i),
      Thermal.Bond.read ν hS f (reciprocal (u i) (hu i)) F⟫_ℝ)
      p (𝓝 ⟪w,probe Q F⟫_ℝ) :=
  (h F).congr fun i => innerWall_pair hν hS f (hu i) hF

theorem origin (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hK : 0 < K) (hm : ∀ᶠ i in p, Retained ν ρ K (u i)) (ht : s.val ≤ 1) :
    ∃ w : Magnetic Q, ‖w‖ ≤ K * (s.val/8)^(-ρ) ∧ Origin ν hS f h.pos p s w := by
  have hp : 0 < s.val := s.property
  have hh := Dual.relative (a := s.val/8) hν (h.strict.tendsto_atTop.mono_left hk)
    hm (by positivity) (by linarith only [ht])
  exact Barrier.Compact.weak (x := fun i => innerWall ν s (u i)) hS h.limit.1 hk
    (by positivity) (hh.mono fun i hi => (innerWall_norm hν s (u i)).trans_le hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
