module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Row

/-! Signed magnetic words in cylinder units. An insertion lies between
two separated spheres. Its adjoint reverses the signs and reflects the
points about the intermediate sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

structure Sheet where
  n : ℕ
  q : Fin n → Bool
  z : Config 2 n
  good : Good z

def Sheet.outer (a : Sheet) : Config 2 a.n := inversion ∘ a.z

def Sheet.conjugate (a : Sheet) : Sheet :=
  { a with q := fun i => !(a.q i) }

def Sheet.word (a : Sheet) (l : Spin.Color a.n) := a.good.word l

def Sheet.mass (a : Sheet) (Δ : ℝ) := ∏ i, Buffer.mass Δ (a.z i)

def reading (K : Kernel 2) (Δ : ℝ) (q : Fin n → Bool) (z : Config 2 n) :=
  ∑ l : Spin.Color n, (product q l).re * cylinder (magneticExtension K) Δ l z

def gram (K : Kernel 2) (Δ : ℝ) (a b : Sheet) :=
  reading K Δ (Fin.append (fun i => !(a.q i)) b.q) (Fin.append a.outer b.z)

structure Slice (s : ℝ) extends Sheet where
  pos : 0 < s
  small : s ≤ 1/4
  lower : ∀ i, 2*s ≤ radius (z i)
  upper : ∀ i, radius (z i) ≤ 1/2

namespace Slice

variable (P : Slice s) (a : Sheet)

include P in
theorem unit : UnitRadius s := ⟨P.pos,P.small.trans (by norm_num)⟩

theorem push_good :
    Good (Fin.append P.z (s • a.z)) := by
  have ha := a.good.shrink P.pos P.unit.2
  refine ⟨Fin.append_injective_iff.mpr ⟨P.good.1,ha.1,?_⟩,?_,?_⟩
  · intro i j hj
    have h₁ := P.lower i
    rw [hj,Pi.smul_apply,radius_smul P.pos.le] at h₁
    have h₂ := mul_lt_of_lt_one_right P.pos (a.good.2.2 j)
    linarith only [h₁,h₂,P.pos]
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact P.good.2.1 _
    | right i => rw [Fin.append_right]; exact ha.2.1 _
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact P.good.2.2 _
  | right i => rw [Fin.append_right]; exact ha.2.2 _

def push : Sheet :=
  ⟨P.n+a.n,Fin.append P.q a.q,Fin.append P.z (s • a.z),P.push_good a⟩

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
