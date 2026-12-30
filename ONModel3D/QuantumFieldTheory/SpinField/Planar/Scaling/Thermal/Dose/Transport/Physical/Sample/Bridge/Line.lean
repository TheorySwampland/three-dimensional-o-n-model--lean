module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Line

/-! Two transmitted centered scalar vectors in the first magnetic
band lie on one line. Only their magnetic test readings are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge

open Submodule Set
open scoped InnerProductSpace

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open NonGaussian (betaChi)
open Stress Stress.Insertion.Radial
open Stress.Multiple.Expansion.Window (Valid)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Uniqueness.Rank.Radial

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

local notation "K₀" => magneticExtension (normalizedKernel Q)
local notation "δ" => dimension p Q

open Selection.Threshold (Fiber band)
open Thermal.Dose.Recovery (candidate)
open Thermal.Dose.Neutral.Dipole (vacuum)

variable {P : Fiber} [CompleteSpace P.E] {I : Type*} {m : I → ℕ}
    {f : ∀ i, Fin (m i) → RealTest} {X : (Σ i, Spin.Color (m i)) → P.E}
    {D : P.E →L[ℝ] P.E} {ω : P.E}

local notation "e" => candidate p Q
local notation "Y" => readings K₀ δ f

def ScalarOn (X : (Σ i, Spin.Color (m i)) → P.E) (ω z : P.E) : Prop :=
  ⟪z,ω⟫_ℝ = 0 ∧ ∀ i, Spin.Invariant (fun j => ⟪z,X ⟨i,j⟩⟫_ℝ)

theorem collinear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hr : Uniqueness.Realizes ν S p u Q)
    (hf : ∀ i, Valid (f i))
    (hω : ∃ i, X i = ω ∧ Y i = vacuum (normalizedKernel Q) δ)
    (ht : ∀ z ∈ P.magnetic, (∀ i, ⟪z,X i⟫_ℝ = 0) → z = 0)
    (hg : ∀ i j, ⟪Y i,Y j⟫_ℝ = ⟪D.adjoint (X i),D.adjoint (X j)⟫_ℝ)
    (hn : ∀ i, ∃ j, P.heat (D.adjoint (X i)) = D.adjoint (X j) ∧
      flow K₀ δ (Real.exp (-1)) (Y i) = Y j)
    {x y : P.E} (hx : x ∈ band P.heat e) (hy : y ∈ band P.heat e)
    (hm : D x ∈ P.magnetic) (hm' : D y ∈ P.magnetic)
    (hs : ScalarOn X ω (D x)) (hs' : ScalarOn X ω (D y))
    (hy' : D y ≠ 0) : ∃ c : ℝ, D x = c • D y := by
  have g := (Thermal.Dose.Sphere.Scale.measured hν hS hp hw hr.cluster).1
  obtain ⟨R,hR,hpair,hb⟩ := representation (P := P) g.conformal g.bounded
    (u := Y) (v := fun i => D.adjoint (X i)) hg hn
  have ha (z i) : ⟪R z,Y i⟫_ℝ = ⟪D z,X i⟫_ℝ :=
    (hpair z i).trans (ContinuousLinearMap.adjoint_inner_right ..)
  have line (z) (hz : z ∈ band P.heat e) (hi : ScalarOn X ω (D z)) :
      ∃ c : ℝ, c • Thermal.Infrared.Channel.ground g e = R z := by
    rw [← Submodule.mem_span_singleton]
    refine Angular.on_line hν hS hp hw hr.cluster g (R z)
      (neutral hν hS hp hw hr hf (hR z) ?_) ?_ (hb hz)
    · intro i
      have he : (fun j => ⟪R z,Stress.Multiple.Expansion.Window.window K₀ δ j (f i)⟫_ℝ) =
          fun j => ⟪D z,X ⟨i,j⟩⟫_ℝ := funext fun j => ha z ⟨i,j⟩
      rw [he]
      exact hi.2 i
    · obtain ⟨i,hi₁,hi₂⟩ := hω
      rw [← hi₂,ha,hi₁,hi.1]
  obtain ⟨a,ha'⟩ := line x hx hs
  obtain ⟨b,hb'⟩ := line y hy hs'
  have hb₀ : b ≠ 0 := by
    intro he
    rw [he,zero_smul] at hb'
    exact hy' (ht _ hm' fun i => by rw [← ha,← hb',inner_zero_left])
  refine ⟨a / b,sub_eq_zero.mp (ht _ (P.magnetic.sub_mem hm (P.magnetic.smul_mem _ hm'))
    fun i => ?_)⟩
  rw [inner_sub_left,real_inner_smul_left,← ha,← ha,← ha',← hb',real_inner_smul_left,
    real_inner_smul_left,← mul_assoc,div_mul_cancel₀ _ hb₀,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge
end
