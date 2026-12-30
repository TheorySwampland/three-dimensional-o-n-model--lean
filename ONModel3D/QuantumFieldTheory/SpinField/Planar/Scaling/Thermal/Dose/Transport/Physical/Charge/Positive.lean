module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Time
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Ground
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.InnerProductSpace.Convex

/-! Equality in the time heat norm estimate implies stationarity by the maximum
principle. Thus every nonmagnetic component starts at strictly positive energy. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

open UniqueCFT.Diamond.Domain (TubeAxis)

/-- The only vectors retaining their norm under a positive time step are vacua. -/
def SingleVacuum (Ω : H) (p : ℝ → H →L[ℂ] H) : Prop :=
  ∀ b > 0, ∀ x, ‖p b x‖ = ‖x‖ → x = ⟪Ω,x⟫_ℂ • Ω

omit [CompleteSpace H] in
private theorem axis_real (T : TubeAxis H) (x : H) {w : ℂ} (hw : 0 < w.im)
    (he : ‖T.act w x‖ = ‖x‖) (s : ℝ) : T.act s x = T.act 0 x := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let U := {z : ℂ | 0 < z.im}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.imCLM.isLinear 0
  have hd : DiffContOnCl ℂ (fun z => T.act z x) U := by
    refine ⟨(T.upper x).hol,?_⟩
    rw [show U = {z : ℂ | 0 < z.im} from rfl,Complex.closure_setOfPred_lt_im]
    exact (T.upper x).cont
  have hh : IsMaxOn (norm ∘ fun z => T.act z x) U w := isMaxOn_iff.mpr fun z hz =>
    (T.contract (show 0 < z.im from hz).le x).trans_eq he.symm
  have h := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm hc.isPreconnected hu hd hw hh
  exact (h (show (s : ℂ) ∈ closure U by simp [U])).trans
    (h (show (0 : ℂ) ∈ closure U by simp [U])).symm

omit [CompleteSpace H] in
theorem SingleVacuum.radial (hu : SingleVacuum Ω p) (hh : Heats J l p)
    {x : H} (he : unitRadial J l p x = x) : x = ⟪Ω,x⟫_ℂ • Ω := by
  have hb := div_pos (sub_pos.mpr unit_mem.2) (add_pos one_pos unit_mem.1)
  refine hu _ hb x (le_antisymm (hh.contract _ hb.le x) ?_)
  refine le_trans (congrArg norm he).symm.le ?_
  rw [unitRadial,radial_apply,J.push_apply,J.act.norm_map]
  refine (hh.contract _ hb.le _).trans ?_
  rw [J.act.norm_map,(l _).norm_map]

theorem bottom_positive (S : Stage M D P Ω J C l p) (h : Heated M D P C (unitRadial J l p) m)
    (I : Submodule ℂ H) (hI : IsClosed (I : Set H)) (hu : SingleVacuum Ω p) (hm : MagneticSpan D Ω m)
    (χ : (fiber h I hI).Charge) : 0 < (fiber h I hI).bottom χ := by
  let F := fiber h I hI
  have hn := (regular S h I hI).nonneg (F.eigen χ) (F.ground_ne χ)
  refine lt_of_le_of_ne hn fun he => ?_
  have hv := value_bottom h I hI χ
  have hx := hv.eigen
  rw [← he,neg_zero,Real.exp_zero,Complex.ofReal_one,one_smul] at hx
  have hfix := hu.radial S.heats hx
  have hz := ground_killed h I hI χ
  rw [hfix,map_smul,hm.fixed,← hfix] at hz
  have hv₁ := hv.unit
  rw [hz,norm_zero] at hv₁
  exact zero_ne_one hv₁

end

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Rigid.Special
open Equator.Rigid.Special.Axis.Dilation (Space Speed core unit Reality.plane)
open Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.Pressure (heat)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net (Light.Plane.realize hν v₀ τ) N J
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ
local notation "Θ" => Reality.plane hν v₀ τ

theorem physical_unique {V : ℝ → Motion (Hilbert hν v₀ τ)} (S₀ : Space G T V) :
    SingleVacuum Ω (heat S₀.clock) := by
  intro b hb x hx
  rw [heat_time hν hS ha hl hn hu hW ht he S₀ hb.le] at hx
  refine Lower.Surface.time_unique (Planar.Recovery.Plane.Physical.generation hν hS ha hl hn hu hW ht he)
    (Lower.Duality.exterior_actual hν hW τ) (Planar.Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he)
    (Planar.Recovery.Plane.Cone.Physical.spatial hν hW τ)
    (Planar.Recovery.Plane.Cone.Physical.translation_vacuum hν hW τ)
    (Planar.Recovery.Plane.Cone.Physical.zero_energy hν hW τ) x fun s => ?_
  rw [Planar.Recovery.Plane.Cone.Physical.translation_time]
  have hi : Light.Plane.time hν v₀ τ s x = Light.Plane.time hν v₀ τ 0 x :=
    axis_real (Lower.Surface.clockAxis hν v₀ τ) x (w := (b : ℂ) * Complex.I) (by simpa using hb) hx s
  rw [hi,Light.Plane.time_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
