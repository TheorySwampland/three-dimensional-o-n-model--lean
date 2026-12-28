module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Cauchy

/-!
# Lattice tests for one fixed selection of positive widths

The packet records the local source and the finitely many stress
observables. Its convergence is tested only against exterior magnetic
probes. The reflected norm of the whole packet is estimated before
taking the limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planeNorm)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {p C D E ρ δ : ℝ} {bs : List (Point 2)}
    {u : Config 2 bs.length} {H : Reading} {m : ℕ} {y : Config 2 m}

def cost (p C ρ : ℝ) (bs : List (Point 2)) : Fin (bs.length+1) → ℝ :=
  Fin.cons (C * ρ ^ (-p)) (fun i => C * ρ ^ (-(3:ℝ)) * ‖bs.get i‖)

theorem prod_size (bs : List (Point 2)) : (∏ i, ‖bs.get i‖) = size bs := by
  rw [← List.prod_ofFn, show List.ofFn (fun i => ‖bs.get i‖) =
    (List.ofFn bs.get).map norm from List.map_ofFn.symm, List.ofFn_get]
  rfl

theorem prod_cost (p C : ℝ) (hρ : 0 < ρ) (bs : List (Point 2)) :
    (∏ i, cost p C ρ bs i) =
      C^(bs.length+1) * ρ ^ (-(p+3*(bs.length:ℝ))) * size bs := by
  rw [Fin.prod_univ_succ]
  simp only [cost,Fin.cons_zero,Fin.cons_succ,Finset.prod_mul_distrib,Fin.prod_const,prod_size]
  rw [← Real.rpow_mul_natCast hρ.le,neg_add,neg_mul,Real.rpow_add hρ,pow_succ]
  ring

def Tested (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (p C ρ : ℝ) (bs : List (Point 2)) (u : Config 2 bs.length) (H : Reading) : Prop :=
  ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
    ∃ P : Packet n (inner ρ u) (fun _ => width bs.length ρ) (cost p C ρ bs),
      ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Exterior ρ y →
        Tendsto (fun j => pairing ν (P.value j) (probe z (n j) l y)) atTop (𝓝 (H m l y))

theorem Tested.point (h : Tested ν z p C ρ bs u H) (hc : Compact.ProductControl ν D)
    (hD : 0 < D) (hρ : 0 < ρ) (hr : ρ < δ) (hu : u ∈ shell bs.length)
    (l : Fin m → Fin 2) (hy : Clear δ y) (he : Exterior ρ y)
    (hQ : ∀ {n : ℕ → ℕ}, Tendsto n atTop atTop →
      ∃ Q : Packet n y (fun _ => δ) (fun _ => E), ∀ j, Q.value j = probe z (n j) l y) :
    |H m l y| ≤ (D^(bs.length+1+m) * C^(bs.length+1) * E^m) *
      ρ ^ (-(p+3*(bs.length:ℝ))) * size bs := by
  obtain ⟨n,hn,P,hP⟩ := h
  obtain ⟨Q,hq⟩ := hQ hn
  refine le_of_tendsto (hP l he).abs ?_
  filter_upwards [P.pairing_bound Q hc hD hn (radii_pos _ _ hρ hy.pos)
    (placed_apart hy hρ hr hu)] with j hj
  rw [← hq j]
  refine hj.trans_eq ?_
  rw [prod_cost _ _ hρ, Fin.prod_const]
  ring

theorem Tested.plane (h : Tested ν z p C ρ bs u H)
    (hν : IsFreeBoundaryState betaChi ν) (hm : ∀ m, HasSpinKernelLimit ν z K m)
    (hc : Compact.ProductControl ν D) (hD : 0 < D) (hC : 0 < C)
    (hρ : 0 < ρ) (hu : u ∈ shell bs.length)
    {ι : Type} [Fintype ι] (a : ι → PlaneWord ρ) (w : ι → ℝ) :
    |∑ i, w i * H (a i).length (a i).label (a i).point| ≤
      (D^(bs.length+1) * C^(bs.length+1)) * ρ ^ (-(p+3*(bs.length:ℝ))) *
        (size bs * planeNorm K ρ a w) := by
  obtain ⟨n,hn,P,hP⟩ := h
  have hsep (i : Fin (bs.length+1)) : 2 * (inner ρ u i 0 + width bs.length ρ) < ρ := by
    have hh : inner ρ u i 0 ≤ ρ/32 :=
      (le_abs_self _).trans ((norm_le_pi_norm (inner ρ u i) 0).trans (inner_le hρ hu i))
    linarith only [hh,hρ,width_small bs.length hρ]
  have hb := P.below hn hρ hsep
  have hs := P.mirror_bound hc hD hn hρ (fun _ => width_pos _ hρ) (doubled_apart hρ hu)
  have hl (v : PlaneWord ρ) : Tendsto
      (fun j => pairing ν (P.value j) (Sphere.sample z (n j) v)) atTop
        (𝓝 (H v.length v.label v.point)) := hP v.label (plane_exterior hρ v)
  have hh := Sphere.plane_cauchy_of_limit hν hm hn hρ hb hs hl a w
  have hv := Real.sqrt_le_sqrt hh
  rw [prod_cost p C hρ,Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by have := size_nonneg bs; positivity)] at hv
  exact hv.trans_eq (by unfold planeNorm; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
