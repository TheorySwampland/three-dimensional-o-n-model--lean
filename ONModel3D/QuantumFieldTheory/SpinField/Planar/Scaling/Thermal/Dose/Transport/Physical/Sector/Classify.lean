module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Atomic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Occurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Sector
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Cover

/-! Nontrivial occurring characters label exactly the nonmagnetic components
of the real fiber. The trivial character labels the magnetic projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open Equator.Loop.Time.Light.Symmetry
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j : E →ₗᵢ[ℂ] H}
open Thermal.Exclusion.Detection.Positive.Cross.Signed (Label Sector)

variable {Γ : Type} [AddCommGroup Γ] (A : Alphabet (stabilizer M j) Γ)
    (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI
local notation "pχ" => piece h I hI

namespace Model

variable (a : Model M D Ω J K m j)

theorem value_ne (χ : (F).Charge) : V ((F).ground χ) ≠ 0 := by
  intro hz
  exact (F).ground_ne χ (value_injective h I hI (hz.trans (value_zero h I hI).symm))

theorem charge_eq {χ ψ : (F).Charge} (he : pχ ψ (V ((F).ground χ)) = V ((F).ground χ)) :
    χ = ψ := by
  by_contra hne
  rw [← value_project,(F).other _ _ hne,value_zero] at he
  exact value_ne h I hI χ he.symm

include a

theorem neutral (x) : Has (A.tag 0) x ↔ m x = x :=
  (A.invariant x).trans (a.invariant x)

theorem label (χ : (F).Charge) :
    ∃ k : Label Γ, ∀ x, Has (A.tag k.val) x ↔ pχ χ x = x := by
  have hv := value_bottom h I hI χ
  obtain ⟨ψ,hψ⟩ := a.character h hv
  obtain ⟨k,hk⟩ := A.hits ψ ⟨_,(hψ _).mpr hv.own,value_ne h I hI χ⟩
  have hne : k ≠ 0 := by
    intro he
    rw [he] at hk
    have hx := (hψ _).mpr hv.own
    rw [← hk,a.neutral A,ground_killed] at hx
    exact value_ne h I hI χ hx.symm
  exact ⟨⟨k,hne⟩,by rw [show (⟨k,hne⟩ : Label Γ).val = k from rfl,hk]; exact hψ⟩

theorem component (k : Label Γ) :
    ∃ χ : (F).Charge, ∀ x, Has (A.tag k.val) x ↔ pχ χ x = x := by
  obtain ⟨x,hx,hn⟩ := A.occurs k.val
  have hz : m x = 0 := by
    by_contra hz
    have hfix : Has (A.tag 0) (m x) :=
      (a.neutral A _).mpr (DFunLike.congr_fun h.idem x)
    exact k.property (A.unique (a.acts h.mem hx) hfix hz)
  by_contra hnone
  obtain ⟨_,_,⟨B⟩⟩ := h.board
  refine hn (covered B h.masa h.keeps h.adjoint h.compact h.pos h.mem h.commute hz ?_)
  intro v d q hv hm
  by_contra hq
  obtain ⟨ψ,hψ⟩ := a.character h hv
  have he := unique hq (a.acts hv.mem hx) ((hψ _).mpr (DFunLike.congr_fun hv.idem x))
  let χ : Charge D P K m := ⟨v,⟨d,q,hv⟩,hm⟩
  have hh : pχ χ = q := (value_bottom h I hI χ).same h hv
  exact hnone ⟨χ,by rw [hh,he]; exact hψ⟩

theorem classify : ∃ f : Label Γ → (F).Charge, Function.Bijective f ∧
    ∀ k x, Has (A.tag k.val) x ↔ pχ (f k) x = x := by
  choose f hf using a.component A h I hI
  refine ⟨f,⟨?_,?_⟩,hf⟩
  · intro k b hkb
    have hi := (value_bottom h I hI (f k)).own
    refine Subtype.ext (A.unique ((hf k _).mpr hi) ((hf b _).mpr ?_) (value_ne h I hI (f k)))
    rw [← hkb]
    exact hi
  · intro χ
    obtain ⟨k,hk⟩ := a.label A h I hI χ
    exact ⟨k,charge_eq h I hI ((hk _).mp ((hf k _).mpr (value_bottom h I hI (f k)).own))⟩

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
