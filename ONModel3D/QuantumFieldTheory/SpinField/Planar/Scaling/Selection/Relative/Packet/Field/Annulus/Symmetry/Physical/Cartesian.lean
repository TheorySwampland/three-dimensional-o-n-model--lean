module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Second

/-! Convert charged annular estimates to real component readings. The
orientation of each polarization term puts the inner surplus on the negative
side, so all signed terms share the same comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Charge (reading)
open Stress.Fusion.Odd (shrink StationaryTerm)
open scoped Topology InnerProductSpace Classical

variable {ν : Collision.State} {K : Kernel 2} {Δ d : ℝ}
    {A B P N : List (Point 2)} {m n : ℕ}

open Stress.Fusion.Cartesian (group group_perm group_map length_group group_nodup)
open Stress.Fusion.Odd (coeff distinct_word)
open Stress.Fusion.Odd.Layer (eventually_unit)
open Stress.Insertion.Radial

def Charged (K : Kernel 2) (Δ d : ℝ) : Prop :=
  ∀ {A B P N : List (Point 2)}, (A++B).Nodup → (0 :: (P++N)).Nodup →
    A.length ≤ B.length → Even (A.length+B.length) →
    StationaryTerm d (fun s : ℝ => s ^ (((A.length:ℝ)+B.length)*Δ) *
      reading K 1 (shrink s A ++ P) (shrink s B ++ N))

namespace Sample

variable (h : Sample ν K) (hg : Thermal.Dose.Leg.Geometry K Δ) (hc : Charged K Δ d)
include h hc

theorem cartesian (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    {x : Config 2 n} {y : Config 2 m}
    (he : Even n) (hi : Function.Injective x) (hj : Function.Injective (Fin.cons 0 y)) :
    StationaryTerm d (fun s : ℝ => s ^ ((n:ℝ) * Δ) *
      K (m+n) (Fin.append k l) (Fin.append y ((s • ·) ∘ x))) := by
  let t (b : Fin n → Bool) : Bool :=
    decide ((group x b true).length ≤ (group x b false).length)
  have horient (b) : (group x b (t b)).length ≤ (group x b (!(t b))).length := by
    by_cases heq : (group x b true).length ≤ (group x b false).length
    · simpa only [t,decide_eq_true heq,Bool.not_true] using heq
    simpa only [t,decide_eq_false heq,Bool.not_false] using (not_le.mp heq).le
  have hpart (b : Fin n → Bool) (e : Fin m → Bool) :
      StationaryTerm d (fun s : ℝ => (coeff l b * coeff k e).re *
        (s ^ ((n:ℝ)*Δ) * reading K 1 (shrink s (group x b (t b)) ++ group y e (t b))
          (shrink s (group x b (!(t b))) ++ group y e (!(t b))))) := by
    have hh := hc ((group_perm x b (t b)).nodup_iff.mp (List.nodup_ofFn.mpr hi))
      (group_nodup hj e (t b)) (horient b) (by rw [length_group]; exact he)
    simp only [← Nat.cast_add,length_group] at hh
    exact hh.const_mul _
  refine (StationaryTerm.sum fun b => StationaryTerm.sum (hpart b)).congr ?_
  filter_upwards [distinct_word hi hj] with s hs
  rw [h.reconstruct l k hs t]
  simp only [group_map,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hg

theorem stationary (a : Word) (ha : Even a.length) :
    StationaryTerm d (fun s : ℝ => ⟪vector (magneticExtension K) Δ a,
      flow (magneticExtension K) Δ s (vector (magneticExtension K) Δ a)⟫_ℝ) := by
  have he := h.cartesian hc a.label a.label ha a.distinct (Fusion.Odd.Layer.centered_outer a)
  refine (he.const_mul (a.scale Δ)⁻¹).congr ?_
  filter_upwards [eventually_unit] with s hs
  have hi := Fusion.Odd.Layer.normalized_read hg.conformal hg.bounded a a hs
  rw [Fusion.Odd.Layer.normalized,smul_apply,real_inner_smul_right,sub_mul,one_mul,
    Real.rpow_sub hs.1,div_eq_mul_inv] at hi
  have hp := Real.rpow_pos_of_pos hs.1 Δ
  apply mul_left_cancel₀ (inv_ne_zero hp.ne')
  rw [hi]
  ring

theorem difference {x : Space (magneticExtension K) Δ}
    (hx : x ∈ Band (magneticExtension K) Δ d) {r : ℝ} (hr : UnitRadius r)
    (w : Word) (he : Even w.length) :
    ⟪x,vector (magneticExtension K) Δ w -
      flow (magneticExtension K) Δ r (vector (magneticExtension K) Δ w)⟫_ℝ = 0 :=
  Fusion.Odd.Second.band_zero hg.conformal hg.bounded hx
    (Fusion.Odd.Second.difference hg.conformal hg.bounded (h.stationary hg hc w he) hr)

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
