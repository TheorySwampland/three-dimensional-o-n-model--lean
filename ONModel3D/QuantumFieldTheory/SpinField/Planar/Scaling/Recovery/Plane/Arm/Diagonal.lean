module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Reducing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Input

/-! Local real magnetic multipliers generate a commuting algebra on the physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal


open Set ContinuousLinearMap
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Contact.Outer.Multiply
open Recover (pullback pullback_star)
open Magnetic (op op_self op_multiply multiply)
open UniqueCFT.Entropy.Planar (Operators algebra mem_algebra algebra_le algebra_commutant
  algebra_apart mem_dual)
open Hole (Reading)
open scoped Pointwise

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Ultrafilter Index} (p : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer)
    (M : Set ℂ → VonNeumannAlgebra H) (j : E →ₗᵢ[ℂ] H)

/-- A true diagonal reading that acts locally on the physical space
and preserves the embedded time-zero space. -/
def generators : Operators H :=
  {X | ∃ (C : Set ℂ) (_ : IsOpen C) (_ : Bornology.IsBounded C) (a : ℕ → Reading),
    Reduces p (M C) (op V a) ∧ pullback p (op V a) = X ∧
    ∀ x, ∃ y, X (j x) = j y}

def net : VonNeumannAlgebra H := algebra (fun _ => generators p M j) univ

variable {p M j} {X Y : H →L[ℂ] H}

theorem mem_net (hx : X ∈ generators p M j) : X ∈ net p M j := mem_algebra hx

theorem self (hx : X ∈ generators p M j) : IsSelfAdjoint X := by
  obtain ⟨_,_,_,a,_,rfl,_⟩ := hx
  change star (pullback p (op V a)) = _
  rw [← pullback_star,(op_self V a).star_eq]

theorem op_commute (V : Ultrafilter Index) (a b : ℕ → Reading) : Commute (op V a) (op V b) := by
  change op V a * op V b = op V b * op V a
  rw [← op_multiply]
  apply Ultra.operator_mul
  refine .of_forall fun z => ?_
  change Reading.rowMultiplier (fun n => multiply (a n) (b n)) z =
    Reading.rowMultiplier b z * Reading.rowMultiplier a z
  simp only [Reading.rowMultiplier,← map_mul,Matrix.diagonal_mul_diagonal,Magnetic.wave_multiply,
    Complex.ofReal_mul,mul_comm]

theorem commute (hx : X ∈ generators p M j) (hy : Y ∈ generators p M j) : Commute X Y := by
  obtain ⟨_,_,_,a,ha,rfl,_⟩ := hx
  obtain ⟨_,_,_,b,hb,rfl,_⟩ := hy
  change pullback p (op V a) * pullback p (op V b) = pullback p (op V b) * pullback p (op V a)
  rw [← ha.left,(op_commute V a b).eq,hb.left]

theorem abelian : net p M j ≤ (net p M j).commutant := by
  apply algebra_apart
  · intro X hx
    rw [(self hx).star_eq]
    exact hx
  · exact fun _ hx _ hy => (commute hx hy).eq

theorem localize (h : ∀ C, IsOpen C → Bornology.IsBounded C →
    ∀ A ∈ M C, A ∈ net p M j → Commute X A) : X ∈ (net p M j).commutant := by
  rw [net,algebra_commutant,mem_dual]
  intro A hA
  have ha : A ∈ generators p M j := by
    rcases hA with hA | hA
    · exact hA
    have h' : star A ∈ generators p M j := hA
    have he := (self h').star_eq
    rw [star_star] at he
    rwa [he]
  have hm := mem_net ha
  obtain ⟨C,ho,hb,_,hx,rfl,_⟩ := ha
  exact (h C ho hb _ hx.mem hm).symm

variable [CompleteSpace E]

theorem preserves (hX : X ∈ net p M j) (x : H) (hx : x ∈ range j) : X x ∈ range j := by
  let K : ClosedSubmodule ℂ H := ⟨j.toLinearMap.range,j.isometry.isClosedEmbedding.isClosed_range⟩
  have hi : net p M j ≤ Protect.reducing K := by
    apply algebra_le.mpr
    intro A hA
    rw [Protect.mem_reducing,(self hA).star_eq,and_self]
    obtain ⟨_,_,_,_,_,_,ha⟩ := hA
    rintro _ ⟨v,rfl⟩
    obtain ⟨y,hy⟩ := ha v
    exact ⟨y,hy.symm⟩
  exact ((Protect.mem_reducing K X).mp (hi hX)).1 x hx

theorem orbit_le {Ω : H} (hΩ : Ω ∈ range j) :
    closure (range fun A : net p M j => A.val Ω) ⊆ range j := by
  apply closure_minimal _ j.isometry.isClosedEmbedding.isClosed_range
  rintro _ ⟨A,rfl⟩
  exact preserves A.property Ω hΩ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal
end
