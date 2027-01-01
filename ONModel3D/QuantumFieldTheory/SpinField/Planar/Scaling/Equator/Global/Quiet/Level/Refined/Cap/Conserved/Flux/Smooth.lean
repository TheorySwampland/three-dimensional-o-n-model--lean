module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Measure
import Mathlib.Tactic.Ring

/-! Differentiating the moving insertion centre puts the lowering generator on the exterior word, with arbitrary radial degree. -/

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

include hc hb

theorem smooth
    (hv : Eigen G Δ d v) (l : Fin n → Fin 2) {p : Point 2 × Config 2 n}
    (hd : Function.Injective (Fin.cons p.1 p.2)) :
    ContDiffAt ℝ ∞ (fun p : Point 2 × Config 2 n => read G Δ d l p.1 p.2 v) p := by
  have hj : Continuous fun q : Point 2 × Config 2 n =>
      (Fin.cons q.1 q.2 : Config 2 (n+1)) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  obtain ⟨L,hL,hm,hu⟩ := exists_compact_subset
    ((Stress.Fixed.Construction.isOpen_injective_config (n+1)).preimage hj) hd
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
  refine ((contDiffAt_const (c := r ^ ((n:ℝ)*Δ+d))).mul (hs₁.mul hs₃)).congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hm] with q hq
  exact formula hc hb hv l (hi q hq) hr (he q hq)

open Stress.WardFlux.Single

theorem derivative
    (hv : Eigen G Δ d v) (l : Fin n → Fin 2)
    (hd : Function.Injective (Fin.cons x y)) (hr : 0 < r)
    (he : ∀ j, 1 < radius (magnify r (x,y) j)) (i : Fin 3) :
    fderiv ℝ (fun z => read G Δ d l z y v) x (axis i) =
      r ^ ((n:ℝ)*Δ + d) * (size Δ (inversion ∘ magnify r (x,y)) *
        (r * ⟪v,K G Δ l (inversion ∘ magnify r (x,y)) i⟫)) := by
  let z := inversion ∘ magnify r (x,y)
  have hy := (Fin.cons_injective_iff.mp hd).2
  have hz : Good z := (external l (magnify_injective (p := (x,y)) hr hy) he).good
  have hg := (smooth hc hb hv l (p := (x,y)) hd).differentiableAt (by simp)
  have hm : DifferentiableAt ℝ (fun u => read G Δ d l u y v) x :=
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
  rw [formula hc hb hv l (p := (x+s • axis i,y)) hs.1 hr hs.2,
    real_inner_smul_right]
  change _ * (size Δ (inversion ∘ magnify r (x+s • axis i,y)) * _) = _
  rw [shift_twist, twist_size hz i Δ (r*s) hne]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
