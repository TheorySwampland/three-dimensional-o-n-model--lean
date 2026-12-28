module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Active

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! The radial joint vector misses all even magnetic words by
internal symmetry. For a single magnetic spectator its coefficient
is precisely a polarized three-point function. -/

open WardFlux WardFlux.Single
open ScalarStressKernel

variable {G H : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2}
    {n : ℕ} {x : Point 2} {y : Config 2 n}

open Stress.Visible.Spin

def ThreeVanishing (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ (i j : Fin 2) (a b : Fin 3) (x y z : Point 2), Function.Injective ![x,y,z] →
    G 3 ![.inr (Matrix.single a b 1),.inl i,.inl j] ![x,y,z] = 0

theorem ThreeVanishing.marked (h : ThreeVanishing G)
    (i : Fin 2) (a b : Fin 3) (hn : n = 1) (l : Fin n → Fin 2)
    (hx : Function.Injective (Fin.cons x (Fin.cons 0 y))) :
    entry G (Fin.cons i l) (Fin.cons 0 y) a b x = 0 := by
  subst n
  have he : Fin.cons x (Fin.cons 0 y) = ![x,0,y 0] := by
    funext k
    fin_cases k <;> rfl
  have hl : (Fin.cons (.inr (Matrix.single a b 1)) (.inl ∘ Fin.cons i l) :
      Fin 3 → Fin 2 ⊕ Tensor) = ![.inr (Matrix.single a b 1),.inl i,.inl (l 0)] := by
    funext k
    fin_cases k <;> rfl
  rw [entry,hl,he]
  exact h _ _ _ _ _ _ _ (he ▸ hx)

theorem joint_short (hc : H.IsConformal (fun _ => Δ)) (hb : BoundedOrbit H Δ)
    {T : Family (Primary H Δ 3)} (hn : ∀ a b, Neutral (T a b).val)
    (hp : (active H Δ (values T)).IsPrimary (fun _ => Δ))
    (h₃ : ThreeVanishing (active H Δ (values T)))
    (R : Representation H (active H Δ (values T)) Δ)
    (i : Fin 2) (a b : Fin 3) (hu : u ∈ transition) :
    Short (R.joint i a b u) := by
  intro w hw
  obtain ⟨hu₀,hu₁⟩ := transition_inside hu
  have hd : Function.Injective (Fin.cons u (Fin.cons 0 w.outer)) :=
    double_distinct hu₀ hu₁ w.good
  have he : entry (active H Δ (values T)) (Fin.cons i w.label) (Fin.cons 0 w.outer)
      a b u = 0 := by
    rcases hw with ho|h
    · rw [active_entry,values,evaluate_eq hc hb (T a b).property.1 _ hd
        (by norm_num : (0 : ℝ) < 32) (marked_chart hu w)]
      exact neutral_odd (hn a b) ho.add_one
        (Fin.cons_injective_iff.mp hd).2 (by norm_num) (marked_chart hu w)
    exact h₃.marked i a b h _ hd
  have hr := joint_entry hc hb hp R i a b hu unit_one w
  simpa only [flow_one hc hb,one_smul,he,mul_zero] using hr

open QFTInfra.Field.CorrelationFunction

def ExteriorLimit (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ (i : Fin 2) (a b : Fin 3) (u : Point 2), u ∈ transition → ∀ w : Word,
    Tendsto (fun t : ℝ => t^3 * entry G (Fin.cons i w.label) (Fin.cons 0 w.outer)
      a b (t • u)) (𝓝[>] 0) (𝓝 0)

theorem exterior_limit {K : Kernel 2} {T : Family (Primary (magneticExtension K) Δ 3)}
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (hΔ : 0 ≤ Δ) (hd : Δ < 3)
    (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ 3)) (hs : Fusion.Odd.Simple K Δ)
    (hn : ∀ a b, Neutral (T a b).val)
    (hp : (active (magneticExtension K) Δ (values T)).IsPrimary (fun _ => Δ))
    (hu : ScaledBound (active (magneticExtension K) Δ (values T)))
    (h₃ : ThreeVanishing (active (magneticExtension K) Δ (values T)))
    (R : Representation (magneticExtension K) (active (magneticExtension K) Δ (values T)) Δ) :
    ExteriorLimit (active (magneticExtension K) Δ (values T)) := by
  intro i a b u h w
  have ht := scale_gain hc hb hΔ hd hf hs (joint_power hc hb hp hu R i a b h)
    (joint_short hc hb hn hp h₃ R i a b h) (vector (magneticExtension K) Δ w)
  have he := ht.const_mul (w.scale Δ)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hl
  have hv : UnitRadius t := ⟨ht,hl.le⟩
  rw [joint_entry hc hb hp R i a b h hv,← mul_assoc (t^(-Δ)),← Real.rpow_add hv.1,
    neg_add_cancel,Real.rpow_zero,one_mul,mul_inv_cancel_left₀ (w.scale_pos Δ).ne']

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
