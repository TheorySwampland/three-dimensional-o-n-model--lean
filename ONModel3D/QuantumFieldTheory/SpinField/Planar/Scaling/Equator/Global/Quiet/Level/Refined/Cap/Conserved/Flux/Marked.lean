module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Representation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The magnetic leg at the origin is inserted through the same annulus operator on every exterior state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (magneticExtension Tensor wardPartial wardPartial_apply)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale flow_outer polarize polarize_single)
open Stress.Multiple.Expansion (outerState)
open Stress.Visible.Spin (Family)
open Stress.WardFlux
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r t s : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ} {V : Family (Space G Δ)}
    {a b i j : Fin 3}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Stress.Insertion.Radial.Mirror (marked marked_chart marked_word marked_size)
open Stress.WardFlux.Single
open Buffer (inserted)
open Compressed (moved shift)
variable {u : Point 2}

theorem marked_factor (Δ d : ℝ) (m : ℕ) :
    (32:ℝ)^(((m+1:ℕ):ℝ)*Δ + d) * energy Δ m (1/16) =
      (32:ℝ)^(Δ+d) * energy Δ m 2 := by
  rw [show (((m+1:ℕ):ℝ)*Δ + d) = Δ+d+(m:ℝ)*Δ by push_cast;ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 32),
    ← energy_eq Δ m (by norm_num : (0:ℝ) < 32),
    mul_assoc,← energy_mul Δ m (by norm_num) (by norm_num)]
  norm_num

theorem marked_packet (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : Slice G Δ d V) (hu : u ∈ transition) (i : Fin 2)
    (P : Space G Δ →L[ℝ] Space G Δ)
    (hp : ∀ w : Word, P (vector G Δ w) = inserted G Δ (marked u) i w)
    (a b : Fin 3) (w : Word) :
    pairingValue (kernel G Δ d V) Δ i a b u w =
      ((32:ℝ)^(Δ+d) * radius (marked u)^(2*Δ)) *
      ⟪(V a b),P (moved G Δ u w)⟫ := by
  let q := external w.label (outer_injective u w) (outer_far hu w)
  have he : moved G Δ u w =
      (energy Δ w.length 2 * (size Δ (shift u w) / w.scale Δ)) • vector G Δ q := by
    rw [vector_eq_state]
    rfl
  have hd : Function.Injective (Fin.cons u (Fin.cons 0 w.outer)) :=
    double_distinct (transition_inside hu).1 (transition_inside hu).2 w.good
  have hv := formula hc hb (h.mode a b) (Fin.cons i w.label)
    (p := (u,Fin.cons 0 w.outer)) hd (by norm_num : (0:ℝ) < 32) (marked_chart hu w)
  rw [marked_size,marked_word] at hv
  rw [he,map_smul,hp,inserted,real_inner_smul_right,real_inner_smul_right]
  have hl : (Sum.inl : Fin 2 → Fin 2 ⊕ Tensor) ∘ Fin.cons i w.label =
      Fin.cons (.inl i) (.inl ∘ w.label) := Fin.comp_cons ..
  rw [pairingValue,correlator,← hl]
  change (w.scale Δ)⁻¹ * kernel G Δ d V _
      (Fin.cons (.inr (Matrix.single a b 1)) (.inl ∘ Fin.cons i w.label))
        (Fin.cons u (Fin.cons 0 w.outer)) = _
  rw [kernel_single]
  dsimp only at hv
  rw [hv]
  change _ = ((32:ℝ)^(Δ+d) * radius (marked u)^(2*Δ)) *
    (energy Δ w.length 2 * (size Δ (shift u w) / w.scale Δ) *
      (energy Δ w.length (1/16) *
        ⟪(V a b),state G Δ (Fin.cons i w.label)
          (Fin.cons (marked u) ((1/16:ℝ) • shift u w))⟫))
  have hpow := marked_factor Δ d w.length
  rw [div_eq_mul_inv _ (w.scale Δ)]
  linear_combination ((w.scale Δ)⁻¹ * radius (marked u)^(2*Δ) *
    energy Δ w.length (1/16) *
    ⟪(V a b),state G Δ (Fin.cons i w.label)
      (Fin.cons (marked u) ((1/16:ℝ) • shift u w))⟫ * size Δ (shift u w)) * hpow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
