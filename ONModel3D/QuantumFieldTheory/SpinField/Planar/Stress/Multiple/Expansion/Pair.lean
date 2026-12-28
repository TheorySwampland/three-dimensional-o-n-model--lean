module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Chart

/-! The testing functional for a moving packet stays fixed near the
center. This gives all center derivatives with the exterior word held
fixed, including the case of no spectators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

open Stress.Geometry
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q t B : ℝ} {A : Tensor} {m n : ℕ}
    {x : Point 2} {y : Config 2 n} {z : Config 2 m}

theorem outerState_pair (hc : G.IsConformal (fun _ => Δ))
    (a : Fin m → Fin 2) (hz : Good z) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (y i)) :
    ⟪state G Δ a z, outerState G Δ l y⟫ =
      spin G (m+n) (Fin.append a l) (Fin.append z y) := by
  have he : state G Δ a z = vector G Δ (hz.word a) := (vector_eq_state G Δ (hz.word a)).symm
  rw [he, outerState_eq G Δ l hy hd, real_inner_smul_right, inner_vector hc, pairing_right hc,
    mul_inv_cancel_left₀ ((external l hy hd).scale_pos Δ).ne', external_outer]
  rfl

theorem outerState_two (hc : G.IsConformal (fun _ => Δ))
    (i : Fin 2) {p r : Point 2} (hz : Good ![p,r]) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    ⟪state G Δ ![i,i] ![p,r], outerState G Δ l y⟫ =
      G (n+2) (Fin.cons (.inl i) (Fin.cons (.inl i) (.inl ∘ l)))
        (Fin.cons p (Fin.cons r y)) := by
  rw [outerState_pair hc _ hz l hy hd]
  exact spin_append_two hc _ _ _ _ _ _ (Fin.append_injective_iff.mpr
    ⟨hz.1, hy, fun k j he => ((hz.2.2 k).trans (hd j)).ne (congrArg radius he)⟩)

theorem move_pair (v x : Point 2) :
    move ![v,-v] x = ![x + v, x - v] := by
  funext j
  fin_cases j <;> simp [move,sub_eq_add_neg,add_comm]

theorem outerState_packet (hc : G.IsConformal (fun _ => Δ))
    (hi : Inside (splitAtom Δ B A) t x)
    (l : Fin n → Fin 2) (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    splitStress G Δ B t A x (.inl ∘ l) y =
      ⟪outerState G Δ l y, splitPacket G Δ B A t x⟫ := by
  have hg (k : Fin 3) (s : Bool) :
      Good ![x + t • faceDirection k s, x - t • faceDirection k s] := by
    rw [← move_pair]
    exact hi (k,s,0)
  rw [real_inner_comm, splitPacket, packet, sum_inner]
  simp only [splitStress, Fintype.sum_prod_type, splitAtom, real_inner_smul_left,
    coefficient, Insertion.Radial.amplitude, color, dir, move_pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [outerState_two hc i (hg k s) l hy hd]
  ring

theorem chart_translate (hc : G.IsConformal (fun _ => Δ)) (hq : 0 < q)
    (ht : 0 < t) (ht' : q * t < 1)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (x p : Point 2) (hd : ∀ i, 1 < radius (magnify q (p,y) i)) :
    splitStress G Δ B t A p (.inl ∘ l) y =
      q ^ ((n:ℝ) * Δ + 3) *
        splitStress G Δ B (q*t) A (q • (p-x)) (.inl ∘ l) (magnify q (x,y)) := by
  have hm := move_split hc one_pos (mul_pos hq ht) A B l
    (magnify_injective (p := (p,y)) hq hy) (fun i => ht'.trans (hd i)) (q • (p-x))
  have he : (fun i => (1:ℝ) • magnify q (p,y) i + q • (p-x)) = magnify q (x,y) := by
    funext i
    simp only [magnify, one_smul, ← smul_add, sub_add_sub_cancel]
  rw [he, one_mul, Real.one_rpow, one_mul] at hm
  rw [normalized_split hc hq ht ht' A B l (p,y) hy hd, inverse_scale hq, hm]

theorem measure_packet (hc : G.IsConformal (fun _ => Δ)) (hq : 0 < q)
    (ht : 0 < t) (ht' : q * t < 1)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (magnify q (x,y) i)) :
    (fun p => splitStress G Δ B t A p (.inl ∘ l) y) =ᶠ[𝓝 x]
      (fun p => measure G Δ l q x y (splitPacket G Δ B A (q*t) (q • (p-x)))) := by
  have he : ∀ᶠ p in 𝓝 x, ∀ i, 1 < radius (magnify q (p,y) i) := by
    refine eventually_all.mpr fun i => ?_
    have hd' : Continuous (fun p => radius (magnify q (p,y) i)) :=
      continuous_radius.comp ((continuous_apply i).comp
        ((continuous_magnify q).comp (continuous_id.prodMk continuous_const)))
    exact (hd'.tendsto x).eventually_const_lt (hd i)
  have hp : Continuous (fun p => q • (p-x)) := by fun_prop
  have hs := hp.tendsto x
  rw [sub_self, smul_zero] at hs
  filter_upwards [he, hs.eventually (inside_eventually (splitAtom_valid Δ B A)
    (mul_pos hq ht) ht')] with p hd' hi
  rw [chart_translate hc hq ht ht' A B l hy x p hd',
    outerState_packet hc hi l (magnify_injective (p := (x,y)) hq hy) hd,
    measure, innerSL_apply_apply, real_inner_smul_left]

theorem measure_jet (hc : G.IsConformal (fun _ => Δ)) (hq : 0 < q)
    (ht : 0 < t) (ht' : q * t < 1)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (magnify q (x,y) i)) (I : List (Fin 3)) :
    jet I (fun p => splitStress G Δ B t A p (.inl ∘ l) y) x =
      q ^ I.length * measure G Δ l q x y (probe G Δ B A I q t) := by
  have hi := (inside_eventually (splitAtom_valid Δ B A) (mul_pos hq ht) ht').self_of_nhds
  exact chart_jet (measure G Δ l q x y)
    (show ContDiffAt ℝ ∞ (splitPacket G Δ B A (q*t)) 0 from packet_smooth hc hi)
    (measure_packet hc hq ht ht' A B l hy hd) I

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
