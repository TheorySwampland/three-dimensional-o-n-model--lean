module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Conclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Ray

/-! Select a diverging tangent scale from any failure of the diagonal
estimate. A shift by one extra gap puts both legs away from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Heated.Insertion.Difference (position_add norm_position)
open scoped Topology

variable {ν : Collision.State} {s : Sequence ν} {K : ℕ} {ε : ℝ}

structure Sample (s : Sequence ν) (K : ℕ) (ε : ℝ) where
  φ : ℕ → ℕ
  u : ℕ → ℕ
  a : ℕ → Site
  b : ℕ → Site
  ha : ∀ i, a i ∈ box (K*s.n (φ i))
  hb : ∀ i, b i ∈ box (K*s.n (φ i))
  bad : ∀ i, ε < |s.ratio (φ i) (a i) (b i)|
  late : Tendsto φ atTop atTop
  pos : ∀ i, 0 < u i
  grows : Tendsto u atTop atTop
  small : Tendsto (fun i => (u i:ℝ) / s.n (φ i)) atTop (𝓝 0)
  gap : ∀ i, (u i:ℝ) * (1/64) ≤ ‖a i-b i‖ ∧ ‖a i-b i‖ ≤ (u i:ℝ) * (1/16)

theorem select (h : ¬ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
    ∀ x ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i),
      t*s.n i ≤ ‖x-y‖ → ‖x-y‖ ≤ 2*(t*s.n i) → |s.ratio i x y| ≤ ε) :
    Nonempty (Sample s K ε) := by
  obtain ⟨t,ht,ht'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp h).and_eventually self_mem_nhdsWithin)
  have hf (i : ℕ) : ∃ j ≥ i, (i:ℝ)+1 ≤ t i*s.n j ∧
      ∃ x ∈ box (K*s.n j), ∃ y ∈ box (K*s.n j),
        t i*s.n j ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 2*(t i*s.n j) ∧ ε < |s.ratio j x y| := by
    have h₁ : 0 < t i := (ht' i).2
    have hh := (tendsto_natCast_atTop_atTop.comp s.late).const_mul_atTop h₁
    obtain ⟨j,hj,hij,hj'⟩ := ((not_eventually.mp (ht' i).1).and_eventually
      ((eventually_ge_atTop i).and (hh.eventually_ge_atTop ((i:ℝ)+1)))).exists
    push Not at hj
    exact ⟨j,hij,hj',hj⟩
  choose φ hφ hq a ha b hb hl hu he using hf
  let u i := 32*⌈t i*s.n (φ i)⌉₊
  have hr (i) : 32*(t i*s.n (φ i)) ≤ (u i:ℝ) ∧ (u i:ℝ) ≤ 64*(t i*s.n (φ i)) := by
    have hp : 1 ≤ t i*s.n (φ i) := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hq i)
    unfold u
    rw [Nat.cast_mul,Nat.cast_ofNat]
    constructor
    · exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
    linarith only [hp,Nat.ceil_lt_add_one (zero_le_one.trans hp)]
  have hi (i : ℕ) : (i:ℝ) < u i := by linarith only [(hr i).1,hq i,Nat.cast_nonneg (α := ℝ) i]
  refine ⟨⟨φ,u,a,b,ha,hb,he,tendsto_atTop_mono hφ tendsto_id,
    fun i => Nat.zero_le i |>.trans_lt (Nat.cast_lt.mp (hi i)),
    tendsto_atTop_mono (fun i => (Nat.cast_lt.mp (hi i)).le) tendsto_id,?_,?_⟩⟩
  · have ht₀ := (tendsto_nhdsWithin_iff.mp ht).1.const_mul (64:ℝ)
    rw [mul_zero] at ht₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht₀
      (fun _ => by positivity) fun i => ?_
    rw [div_le_iff₀ (Nat.cast_pos.mpr (s.pos _)),mul_assoc]
    exact (hr i).2
  intro i
  constructor <;> linarith only [(hr i).1,(hr i).2,hl i,hu i]

namespace Sample

variable (d : Sample s K ε)

def center (i : ℕ) := d.b i - (d.a i - d.b i)

theorem center_box (i) : d.center i ∈ box ((3*K)*s.n (d.φ i)) := by
  have ha := mem_box_norm.mp (d.ha i)
  have hb := mem_box_norm.mp (d.hb i)
  rw [center,mem_box_norm,mul_assoc,Nat.cast_mul,Nat.cast_ofNat]
  exact (norm_sub_le _ _).trans (by linarith only [ha,hb,norm_sub_le (d.a i) (d.b i)])

def point (i) := position (reciprocal (d.u i) (d.pos i)) (d.a i-d.b i)

theorem compact :
    ∃ v : Point 2, v ≠ 0 ∧ ‖v‖ ≤ 1/16 ∧ ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (d.point ∘ j) atTop (𝓝 v) := by
  have h (i) : ‖d.point i‖ ∈ Set.Icc (1/64:ℝ) (1/16) := by
    have hp : (0:ℝ) < d.u i := Nat.cast_pos.mpr (d.pos i)
    rw [point,norm_position,reciprocal,Set.mem_Icc,le_inv_mul_iff₀ hp,inv_mul_le_iff₀ hp]
    exact d.gap i
  have hb (i) : d.point i ∈ Metric.closedBall 0 (1/16) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (h i).2
  obtain ⟨v,hv,j,hj,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  refine ⟨v,?_,hv,j,hj,ht⟩
  have hn : (1/64:ℝ) ≤ ‖v‖ := ge_of_tendsto' ht.norm (fun i => (h (j i)).1)
  exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/64).trans_le hn)

theorem tracks {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {Q : FieldLaw 2}
    {m : Horizon.Scale ν S hS p Q} {j : ℕ → ℕ} {v : Point 2}
    (hm : m.u = d.u ∘ j) (ht : Tendsto (d.point ∘ j) atTop (𝓝 v)) :
    Tendsto (fun i => m.atSite i ∘ ![d.a (j i)-d.center (j i),d.b (j i)-d.center (j i)])
      atTop (𝓝 ![v+v,v]) := by
  have he (i) : m.atSite i (d.a (j i)-d.b (j i)) = d.point (j i) := by
    funext k
    simp only [Horizon.Scale.atSite,point,position,reciprocal,hm,Function.comp_apply]
  refine tendsto_pi_nhds.mpr fun k => ?_
  fin_cases k
  · refine (ht.add ht).congr fun i => ?_
    change d.point (j i) + d.point (j i) = m.atSite i (d.a (j i)-d.center (j i))
    rw [← he,show d.a (j i)-d.center (j i) = (d.a (j i)-d.b (j i)) + (d.a (j i)-d.b (j i))
      by unfold center; abel,Horizon.Scale.atSite,position_add]
  refine ht.congr fun i => ?_
  change d.point (j i) = m.atSite i (d.b (j i)-d.center (j i))
  rw [← he,center,sub_sub_cancel]

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal
end
