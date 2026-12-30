module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Genuine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Physical

/-! Heat-regularized coefficients are determined by independent,
sufficiently distant shifts of both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Light.Plane (count nested_le)
open Recovery.Plane.Cone.Ray (Far Beyond reaches count_limit)
open scoped ComplexInnerProductSpace

variable (τ : ℕ → Band)
    (U : Ultrafilter ℕ) (i : Fin 2) (s : Bool)
variable {l r : ℕ → ℕ}

theorem matrix (hl : Tendsto l U atTop) (hr : Tendsto r U atTop)
    (x y : Ambient τ U) (B : Ambient τ U →L[ℂ] Ambient τ U) (N : ℕ)
    (hz : ∀ p, Far U l N p → ∃ M : ℕ, ∀ q, Far U r M q →
      ⟪move τ U i s p (smooth τ U l x),B (move τ U i s q (smooth τ U r y))⟫ = 0) :
    ⟪smooth τ U l x,B (smooth τ U r y)⟫ = 0 := by
  refine vanish τ U i s hl x (norm_nonneg (B (smooth τ U r y)))
    (f := fun z => ⟪z,B (smooth τ U r y)⟫) (fun _ _ => inner_add_left _ _ _) ?_ N ?_
  · intro z
    exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  intro p hp
  obtain ⟨M,hm⟩ := hz p hp
  let u := move τ U i s p (smooth τ U l x)
  refine vanish τ U i s hr y (mul_nonneg (norm_nonneg u) (norm_nonneg B))
    (f := fun z => ⟪u,B z⟫) (fun z w => by rw [map_add,inner_add_right]) ?_ M hm
  intro z
  refine (norm_inner_le_norm u (B z)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.le_opNorm z) (norm_nonneg _)

def Remote (t : ℕ → ℝ) (B : Ambient τ U →L[ℂ] Ambient τ U) (x y : Ambient τ U) : Prop :=
  ∃ C : ℝ, ∀ p q, Beyond U t C p → Beyond U t C q →
    ⟪move τ U i s p x,B (move τ U i s q y)⟫ = 0

variable {U} {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {B : Ambient τ U →L[ℂ] Ambient τ U} {r : ℝ}

include ht in
theorem unshift (hr : 0 < r) (x y : Ambient τ U)
    (h : Remote τ U i s t B (smooth τ U (count t r) x) (smooth τ U (count t r) y)) :
    ⟪smooth τ U (count t r) x,B (smooth τ U (count t r) y)⟫ = 0 := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨N,hN⟩ := reaches ht hr C
  exact matrix τ U i s (count_limit ht hr) (count_limit ht hr) x y B N
    (fun p hp => ⟨N,fun q hq => hC p q (hN p hp) (hN q hq)⟩)

variable {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
local notation "H" => Hilbert τ (nested_le U hW) ht
local notation "J" => toWhole τ hW ht
local notation "A" => time τ (nested_le U hW) ht ((r:ℂ)*Complex.I)

theorem heated (hr : 0 < r) (x y : H)
    (h : Remote τ U i s t B (J (A x)) (J (A y))) :
    ⟪J (A x),B (J (A y))⟫ = 0 := by
  rw [toWhole_heat τ hW ht hr, toWhole_heat τ hW ht hr] at h ⊢
  exact unshift τ i s ht hr (J x) (J y) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray
end
