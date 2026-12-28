module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Saturation

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! A conserved radial tensor produces a smooth magnetic matrix element.
The derivative of its center is given by the lowering generator acting
on the exterior word. -/

open Multiple.Expansion

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r s t : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ}

open Stress.Geometry

theorem evaluate_formula (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Eigen G Δ 3 v) (l : Fin n → Fin 2) {p : Point 2 × Config 2 n}
    (hp : Function.Injective (Fin.cons p.1 p.2))
    (hr : 0 < r) (hd : ∀ i, 1 < radius (magnify r p i)) :
    evaluate G Δ l p.1 p.2 v =
      r ^ ((n:ℝ)*Δ+3) * (size Δ (inversion ∘ magnify r p) *
        ⟪v,state G Δ l (inversion ∘ magnify r p)⟫_ℝ) := by
  rw [evaluate_eq hc hb hv l hp hr hd,Multiple.Expansion.measure,innerSL_apply_apply,real_inner_smul_left,
    outerState,real_inner_smul_left,real_inner_comm]
  rfl

theorem evaluate_smooth (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Eigen G Δ 3 v) (l : Fin n → Fin 2) {p : Point 2 × Config 2 n}
    (hd : Function.Injective (Fin.cons p.1 p.2)) :
    ContDiffAt ℝ ∞ (fun p : Point 2 × Config 2 n => evaluate G Δ l p.1 p.2 v) p := by
  have hj : Continuous fun q : Point 2 × Config 2 n =>
      (Fin.cons q.1 q.2 : Config 2 (n+1)) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  obtain ⟨L,hL,hm,hu⟩ := exists_compact_subset
    ((Fixed.Construction.isOpen_injective_config (n+1)).preimage hj) hd
  have hi : ∀ q ∈ L, Function.Injective (Fin.cons q.1 q.2) := fun _ hq => hu hq
  obtain ⟨r,hr,he⟩ := chart_size hL hi
  have hp := he p (interior_subset hm)
  let g := fun q : Point 2 × Config 2 n => inversion ∘ magnify r q
  have hg : Good (g p) :=
    (external l (magnify_injective hr (Fin.cons_injective_iff.mp hd).2) hp).good
  have hs : ContDiffAt ℝ ∞ g p := by
    refine contDiffAt_pi.mpr fun i => ?_
    have hq : ContDiffAt ℝ ∞ (fun q : Point 2 × Config 2 n => magnify r q i) p := by
      unfold magnify
      fun_prop
    exact (UniqueCFT.Kelvin.inv_smooth (exterior_ne hp i)).comp p hq
  have hs₁ := (scale_smooth hg Δ Finset.univ).comp p hs
  have hs₂ := (state_smooth hc l hg).comp p hs
  have hs₃ := (contDiffAt_const (c := v)).inner ℝ hs₂
  refine ((contDiffAt_const (c := r ^ ((n:ℝ)*Δ+3))).mul (hs₁.mul hs₃)).congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hm] with q hq
  exact evaluate_formula hc hb hv l (hi q hq) hr (he q hq)

open WardFlux.Single

theorem evaluate_derivative (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Eigen G Δ 3 v) (l : Fin n → Fin 2)
    (hd : Function.Injective (Fin.cons x y)) (hr : 0 < r)
    (he : ∀ j, 1 < radius (magnify r (x,y) j)) (i : Fin 3) :
    fderiv ℝ (fun z => evaluate G Δ l z y v) x (axis i) =
      r ^ ((n:ℝ)*Δ + 3) * (size Δ (inversion ∘ magnify r (x,y)) *
        (r * ⟪v,K G Δ l (inversion ∘ magnify r (x,y)) i⟫_ℝ)) := by
  let z := inversion ∘ magnify r (x,y)
  have hy := (Fin.cons_injective_iff.mp hd).2
  have hz : Good z := (external l (magnify_injective (p := (x,y)) hr hy) he).good
  have hg := (evaluate_smooth hc hb hv l (p := (x,y)) hd).differentiableAt (by simp)
  have hm : DifferentiableAt ℝ (fun u => evaluate G Δ l u y v) x :=
    hg.comp x (f := fun u => (u,y)) (differentiableAt_id.prodMk (differentiableAt_const y))
  have hd₁ := through hm (axis i)
  have ht := (twist_state hc l hz i).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_mul r) (by simp)
  have hd₂ := (hasDerivAt_const (0:ℝ) v).inner ℝ ht
  rw [inner_zero_left, add_zero, mul_one, real_inner_smul_right] at hd₂
  refine hd₁.unique (((hd₂.const_mul (size Δ z)).const_mul _).congr_of_eventuallyEq ?_)
  filter_upwards [eventual_chart hd he i] with s hs
  have hne (k : Fin n) : pole (z k) i (r*s) ≠ 0 := by
    have hp : pole (z k) i (r*s) = magnify r (x+s • axis i,y) k := by
      simp only [z, Function.comp_apply, magnify, pole, inv_twice, ← sub_sub,
        smul_sub, smul_smul]
    rw [hp]
    exact exterior_ne hs.2 k
  dsimp only [Function.comp_apply]
  rw [evaluate_formula hc hb hv l (p := (x+s • axis i,y)) hs.1 hr hs.2,
    real_inner_smul_right]
  change _ * (size Δ (inversion ∘ magnify r (x+s • axis i,y)) * _) = _
  rw [shift_twist, twist_size hz i Δ (r*s) hne]
  ring

open Stress.Visible.Spin

theorem evaluate_divergence (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {T : Family (Primary G Δ 3)} (hT : Covariant (angles hc hb 3) T)
    (l : Fin n → Fin 2) (hd : Function.Injective (Fin.cons x y)) (b : Fin 3) :
    (∑ a, fderiv ℝ (fun z => evaluate G Δ l z y (T a b).val) x (axis a)) = 0 := by
  obtain ⟨r,hr,he⟩ := chart_size (L := {(x,y)}) isCompact_singleton
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hd)
  have h₁ := he _ (Set.mem_singleton _)
  have hm := magnify_injective (p := (x,y)) hr (Fin.cons_injective_iff.mp hd).2
  have hv := divergence hc hb hT b (raw (external l hm h₁))
  simp only [K₀,lin_raw,Word.K,external] at hv
  have hd' (a) := evaluate_derivative hc hb (T a b).property.1 l hd hr h₁ a
  simp only [hd',← Finset.mul_sum,hv,mul_zero]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
