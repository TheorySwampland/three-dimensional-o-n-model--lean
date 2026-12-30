module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Radial

/-! Matching upper growth at small and large scales selects the exact radial exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR

open Critical Filter Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Multiple.Expansion
open Dose.Sphere.Power (First peak)
open Infrared.Wedge (expand)
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q : ℝ} {x : Space G Δ}

/-- Each individual word sees at least the given exponent towards the origin. -/
def Decays (q : ℝ) (x : Space G Δ) : Prop :=
  ∀ a : Word, ∃ C > (0:ℝ), ∀ t : ℝ, UnitRadius t →
    |⟪flow G Δ t x,vector G Δ a⟫_ℝ| ≤ C * t^q

private theorem first_at (b : Modes G Δ q) (hx : x ∈ Band G Δ q) (hn : x ≠ 0) :
    ∃ i, First b x i := by
  classical
  let I := Finset.univ.filter fun i => ⟪(b.basis i).val,x⟫_ℝ ≠ 0
  have hs : I.Nonempty := by
    by_contra h
    apply hn
    rw [expand b hx]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : ⟪(b.basis j).val,x⟫_ℝ = 0 := by
      by_contra he
      exact h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    rw [Modes.component,hz,zero_smul]
  obtain ⟨i,hi,hl⟩ := Finset.exists_min_image I b.degree hs
  exact ⟨i,(Finset.mem_filter.mp hi).2,fun j hj =>
    hl _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

private theorem lowest (b : Modes G Δ q) (hx : x ∈ Band G Δ q)
    {i : Stress.Multiple.Expansion.Index G Δ q} (hi : First b x i) (h : Decays q x) : q ≤ b.degree i := by
  by_contra! hlt
  have hd := sub_pos.mpr hlt
  have hz : peak b x (b.degree i) = 0 := by
    apply inner_vector_ext
    intro a
    obtain ⟨C,hC,hb⟩ := h a
    have hp := (Real.continuousAt_rpow_const 0 _ (Or.inr hd.le)).tendsto
    rw [Real.zero_rpow hd.ne'] at hp
    have hh := (hp.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul C
    rw [mul_zero] at hh
    have hl := hi.limit.inner (𝕜 := ℝ) (tendsto_const_nhds (x := vector G Δ a))
    rw [inner_zero_left]
    refine tendsto_nhds_unique hl (squeeze_zero_norm' ?_ hh)
    filter_upwards [Stress.Fusion.Odd.Layer.eventually_unit] with t ht
    have he : flow G Δ t x = ∑ j, t ^ b.degree j • b.component x j := by
      conv_lhs => rw [expand b hx,map_sum]
      exact Finset.sum_congr rfl fun j _ => b.component_flow ht _ _
    rw [← he,real_inner_smul_left,Real.norm_eq_abs,abs_mul,
      abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos ht.1 _)),Real.rpow_sub ht.1]
    exact (mul_le_mul_of_nonneg_left (hb t ht) (inv_pos.mpr
      (Real.rpow_pos_of_pos ht.1 _)).le).trans_eq (by ring)
  have := hi.positive
  rw [hz,inner_zero_right] at this
  exact this.false

theorem Decays.eigen (h : Decays q x) (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ q)) (hx : x ∈ Band G Δ q) : Eigen G Δ q x := by
  by_cases hn : x = 0
  · intro t _
    rw [hn,map_zero,smul_zero]
  let b := modes hc hb hf
  obtain ⟨i,hi⟩ := first_at b hx hn
  have hl := lowest b hx hi h
  intro t ht
  rw [expand b hx,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : ⟪(b.basis j).val,x⟫_ℝ = 0
  · rw [Modes.component,hz,zero_smul,map_zero,smul_zero]
  have he : b.degree j = q := le_antisymm (b.range j).2 (hl.trans (hi.2 j hz))
  rw [b.component_flow ht,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR
end
