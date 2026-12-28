module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Move the marked magnetic point to an annulus by taking
magnification 32 about the stress center. The distant spectator is
moved by the contracted special conformal map. -/

open Stress.Geometry Stress.Visible.Spin
open WardFlux WardFlux.Single
open Buffer (inserted)
open Compressed (moved shift)
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {u : Point 2}
    {T : Family (Primary G Δ 3)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2}

def marked (u : Point 2) := inversion ((32:ℝ) • (0-u))

theorem marked_shell (hu : u ∈ transition) :
    1/8 ≤ radius (marked u) ∧ radius (marked u) ≤ 1/2 := by
  have hn := (transition_inside hu).1
  have ht := transition_width hu
  have hp : 0 < 32 * radius u := mul_pos (by norm_num) (radius_pos hn)
  rw [marked,zero_sub,inv_radius (smul_ne_zero (by norm_num) (neg_ne_zero.mpr hn)),
    radius_smul (by norm_num),radius_neg,← one_div,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [ht.1,ht.2]

theorem marked_chart (hu : u ∈ transition) (w : Word) :
    ∀ i, 1 < radius (magnify 32 (u,Fin.cons 0 w.outer) i) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [magnify,Fin.cons_zero,zero_sub,radius_smul (by norm_num : (0:ℝ) ≤ 32),
      radius_neg]
    linarith [(transition_width hu).1]
  | succ j =>
    have h : 1 < radius (outer u w j) := outer_far hu w j
    rw [outer,radius_smul (by norm_num)] at h
    simp only [magnify,Fin.cons_succ,radius_smul (by norm_num : (0:ℝ) ≤ 32)]
    linarith only [h]

theorem marked_word (u : Point 2) (w : Word) :
    inversion ∘ magnify 32 (u,Fin.cons 0 w.outer) =
      Fin.cons (marked u) ((1/16:ℝ) • shift u w) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [magnify,marked]
  | succ i =>
    simp only [Function.comp_apply,magnify,Fin.cons_succ,Pi.smul_apply,shift,
      inv_scale (by norm_num : (0:ℝ) < 32),inv_scale (by norm_num : (0:ℝ) < 2),
      smul_smul]
    norm_num

theorem marked_size (Δ : ℝ) (u : Point 2) (w : Word) :
    size Δ (inversion ∘ magnify 32 (u,Fin.cons 0 w.outer)) =
      radius (marked u)^(2*Δ) * (energy Δ w.length (1/16) ^ 2 * size Δ (shift u w)) := by
  rw [marked_word,← size_scale Δ (by norm_num : (0:ℝ) < 1/16)]
  simp only [size,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem marked_factor (Δ : ℝ) (m : ℕ) :
    (32:ℝ)^(((m+1:ℕ):ℝ)*Δ + 3) * energy Δ m (1/16) =
      (32:ℝ)^(Δ+3) * energy Δ m 2 := by
  rw [show (((m+1:ℕ):ℝ)*Δ + 3) = Δ+3+(m:ℝ)*Δ by push_cast;ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 32),
    ← energy_eq Δ m (by norm_num : (0:ℝ) < 32),
    mul_assoc,← energy_mul Δ m (by norm_num) (by norm_num)]
  norm_num

theorem marked_packet (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (T : Family (Primary G Δ 3)) (hu : u ∈ transition) (i : Fin 2)
    (P : Space G Δ →L[ℝ] Space G Δ)
    (hp : ∀ w : Word, P (vector G Δ w) = inserted G Δ (marked u) i w)
    (a b : Fin 3) (w : Word) :
    pairingValue (active G Δ (values T)) Δ i a b u w =
      ((32:ℝ)^(Δ+3) * radius (marked u)^(2*Δ)) *
      ⟪(T a b).val,P (moved G Δ u w)⟫_ℝ := by
  let d := external w.label (outer_injective u w) (outer_far hu w)
  have he : moved G Δ u w =
      (energy Δ w.length 2 * (size Δ (shift u w) / w.scale Δ)) • vector G Δ d := by
    rw [vector_eq_state]
    rfl
  have hd : Function.Injective (Fin.cons u (Fin.cons 0 w.outer)) :=
    double_distinct (transition_inside hu).1 (transition_inside hu).2 w.good
  have hv := evaluate_formula hc hb (T a b).property.1 (Fin.cons i w.label)
    (p := (u,Fin.cons 0 w.outer)) hd (by norm_num : (0:ℝ) < 32) (marked_chart hu w)
  rw [marked_size,marked_word] at hv
  rw [he,map_smul,hp,inserted,real_inner_smul_right,real_inner_smul_right]
  have hl : (Sum.inl : Fin 2 → Fin 2 ⊕ Tensor) ∘ Fin.cons i w.label =
      Fin.cons (.inl i) (.inl ∘ w.label) := Fin.comp_cons ..
  rw [pairingValue,correlator,← hl]
  change (w.scale Δ)⁻¹ * active G Δ (values T) _
      (Fin.cons (.inr (Matrix.single a b 1)) (.inl ∘ Fin.cons i w.label))
        (Fin.cons u (Fin.cons 0 w.outer)) = _
  rw [active_single]
  dsimp only at hv
  rw [values,hv]
  change _ = ((32:ℝ)^(Δ+3) * radius (marked u)^(2*Δ)) *
    (energy Δ w.length 2 * (size Δ (shift u w) / w.scale Δ) *
      (energy Δ w.length (1/16) *
        ⟪(T a b).val,state G Δ (Fin.cons i w.label)
          (Fin.cons (marked u) ((1/16:ℝ) • shift u w))⟫_ℝ))
  have hpow := marked_factor Δ w.length
  rw [div_eq_mul_inv _ (w.scale Δ)]
  linear_combination ((w.scale Δ)⁻¹ * radius (marked u)^(2*Δ) *
    energy Δ w.length (1/16) *
    ⟪(T a b).val,state G Δ (Fin.cons i w.label)
      (Fin.cons (marked u) ((1/16:ℝ) • shift u w))⟫_ℝ * size Δ (shift u w)) * hpow

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
