module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Dyadic

/-! An exterior magnetic probe has an exact preimage at every intermediate radius. The inverse radial contraction is used only on its image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone

open Filter Set Real
open scoped Topology InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {u v x : H} {a b C d : ℝ} {N : ℕ}
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial)
variable {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {r t : ℝ}
local notation "B₀" => radial J l p


def inverse (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (r : ℝ) (v : H) : H :=
  Function.invFun (radial J l p r) v

theorem forward (h : v ∈ range (B₀ r)) :
    B₀ r (inverse J l p r v) = v := Function.invFun_eq h

variable (a₀ : Heats J l p)
include a₀

theorem inj (hr : r ∈ Ioc (0:ℝ) 1) : Function.Injective (B₀ r) := by
  intro y z he
  apply sub_eq_zero.mp
  exact a₀.radial_injective hr (by rw [map_sub,he,sub_self])

theorem backward (hr : r ∈ Ioc (0:ℝ) 1) (v : H) :
    inverse J l p r (B₀ r v) = v :=
  Function.leftInverse_invFun (inj a₀ hr) v

theorem interval (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (h : v ∈ range (B₀ (r*t))) :
    v ∈ range (B₀ r) ∧ B₀ t (inverse J l p (r*t) v) = inverse J l p r v := by
  obtain ⟨u,rfl⟩ := h
  have hm : r*t ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos hr.1 ht.1,(mul_le_of_le_one_right hr.1.le ht.2).trans hr.2⟩
  refine ⟨⟨B₀ t u,a₀.radial_mul hr ht u⟩,?_⟩
  rw [backward a₀ hm,← a₀.radial_mul hr ht,backward a₀ hr]

theorem lift [CompleteSpace H] (hr : r ∈ Ioc (0:ℝ) 1)
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hN : 2*d+2 ≤ N)
    {f : ℕ → H} (hf : ∀ n, ‖f n‖ ≤ C*(level n)^d)
    (he : ∀ n, ‖B₀ (r*r) (f n) - v‖ ≤ C*(level n)^(d-(N:ℝ))) :
    v ∈ range (B₀ r) ∧ ‖inverse J l p r v‖ ≤ C*2^d + fee C d ∧
      ∀ n : ℕ, ‖B₀ r (f n)-inverse J l p r v‖ ≤ fee C d * (1/2:ℝ)^n := by
  obtain ⟨y,hy,h₁,h₂⟩ := dyadic (a₀.radial_symmetric hr) (a₀.radial_contract hr)
    hC hd hN hf (v := v) (fun n => by rw [a₀.radial_mul hr hr]; exact he n)
  refine ⟨⟨y,hy⟩,?_⟩
  rw [← hy,backward a₀ hr]
  exact ⟨h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone
end
