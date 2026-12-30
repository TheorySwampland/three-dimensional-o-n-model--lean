module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Reading

/-! The quarter modular images of positive disk contractions are exact
two-sided tests in the physical fiber. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}


open Thermal.Exclusion.Detection.Positive.Cross
open UniqueCFT.Modular (standard local_graph)
open Quarter

variable (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

variable {A : VonNeumannAlgebra H} {ω : (fiber h I hI).E}

theorem local_onDisk {T : H →L[ℂ] H} (ht : T ∈ A) (hn : ‖T‖ ≤ 1) (hp : ∀ x ∈ P, T x ∈ P) :
    Block.OnDisk F (localized h I hI A.commutant) (lift h I hI T (h.real_keeps hp)) := by
  refine ⟨(lift_norm h I hI _ _).trans hn,fun x hx => ?_,?_⟩
  · rw [value_positive,value_lift]
    exact hp _ ((value_positive h I hI x).mp hx)
  · rintro Y ⟨B,hb,he⟩ x
    refine value_injective h I hI ?_
    rw [value_lift,he,he,value_lift]
    exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hb T ht) _

theorem core_dense (r : Reading A Ω J l p) (hg : Bright.Generates A P) (hω : V ω = Ω) (x : (F).E) :
    x ∈ (Submodule.span ℝ (Block.core (motion S h I hI) ω (localized h I hI A.commutant))).topologicalClosure := by
  refine hg.span h I hI r.disk _ (fun X hx hn hp => ?_) x
  obtain ⟨z,hz⟩ := value_onto h I hI (r.real S h hx hp)
  obtain ⟨_,_,⟨B⟩⟩ := h.board
  have hs := Bright.adjoint_keeps B hp
  let T := lift h I hI (star X) (h.real_keeps hs)
  have ht (y) : V (T y) = star X (V y) := value_lift h I hI _ _ y
  refine ⟨z,⟨T,local_onDisk h I hI (star_mem hx) (by rw [norm_star]; exact hn) hs,?_,?_⟩,hz⟩
  · refine value_injective h I hI ?_
    change V (tick S h I hI (T.adjoint ω)) = _
    rw [value_tick,value_adjoint h I hI ht,← ContinuousLinearMap.star_eq_adjoint,star_star,
      hω,value_terminal,mul_one,hz,r.time X hx]
  · refine value_injective h I hI ?_
    change V (tick S h I hI (T ω)) = V ((motion S h I hI).terminal 1 (mirror S h I hI z))
    rw [value_tick,ht,hω,value_terminal,mul_one,value_mirror,hz,r.flip,
      mid_swap (local_graph r.disk.1 r.disk.2 hx),r.time _ (star_mem hx)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
