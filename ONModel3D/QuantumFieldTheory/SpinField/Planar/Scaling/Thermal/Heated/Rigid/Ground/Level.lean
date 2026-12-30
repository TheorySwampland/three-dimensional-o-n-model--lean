module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Cap

/-! Real exponents for the mirror estimate. The starting wall
only needs one bounded moment of order 128. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open NonGaussian (betaChi)
open Detect (Row gibbsAverage freeCube prediction)
open Truncate (Strong high high_pow high_nonneg)
open Heated.Insertion (Base centered centered_bound centered_depends centered_continuous)
open scoped Topology

open Stress.Fixed.Shell (mirror)

variable {u : ℕ → ℕ} {β : ℕ → ℝ} {μ : ℕ → Collision.State}
    {X : ℕ → Observable} {l : ℕ → Observable → ℝ} {γ d a : ℝ}


structure Level (u : ℕ → ℕ) (β : ℕ → ℝ) (μ : ℕ → Collision.State) : Prop where
  late : Tendsto u atTop atTop
  pos : ∀ i, 0 < u i
  rows : ∀ᶠ i in atTop, Row (β i) (μ i)

structure Initial (u : ℕ → ℕ) (β : ℕ → ℝ) (X : ℕ → Observable) : Prop where
  cont : ∀ i, Continuous (X i)
  localize : ∃ A > (0:ℝ), ∀ᶠ i in atTop,
    DependsOn (X i) (box (2*u i) : Set Site) ∧ high (β i) 128 (X i) (2*u i) ≤ A

def Decay (u : ℕ → ℕ) (μ : ℕ → Collision.State) (X : ℕ → Observable) (d : ℝ) : Prop :=
  ∃ A > (0:ℝ), ∀ L : ℕ, ∀ᶠ i in atTop, ∀ H : ℕ, 4*u i ≤ H → H ≤ L*u i →
    ((H:ℝ)/u i)^d * mirror (μ i) (X i) H ≤ A

def Power (u : ℕ → ℕ) (β : ℕ → ℝ) (l : ℕ → Observable → ℝ) (γ : ℝ) : Prop :=
  ∃ A > (0:ℝ), ∀ k : ℕ, 2 ≤ k → ∀ᶠ i in atTop,
    Strong (β i) 128 (l i) (k*u i) (A * (k:ℝ)^γ)

theorem Level.decay (m : Level u β μ) (B : ℝ)
    (h : ∀ (v H : ℕ → ℕ), StrictMono v → ∀ t : ℝ, 4 ≤ t →
      Tendsto (fun i => (H i:ℝ)/u (v i)) atTop (𝓝 t) →
      ∃ b : ℝ, t^d * b ≤ B ∧
        Tendsto (fun i => mirror (μ (v i)) (X (v i)) (H i)) atTop (𝓝 b)) :
    Decay u μ X d := by
  refine ⟨|B|+1,by positivity,fun L => ?_⟩
  by_contra hb
  obtain ⟨k,hk,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hb)
  push Not at hbad
  obtain ⟨j,_,hj⟩ := strictMono_subseq_of_tendsto_atTop hk
  choose H h₁ h₂ h₃ using fun i => hbad (j i)
  let y i : ℝ := (H i:ℝ)/u (k (j i))
  have hy (i) : y i ∈ Set.Icc (4:ℝ) L := by
    have hu : (0:ℝ) < u (k (j i)) := Nat.cast_pos.mpr (m.pos _)
    exact ⟨(le_div_iff₀ hu).mpr (by exact_mod_cast h₁ i),
      (div_le_iff₀ hu).mpr (by exact_mod_cast h₂ i)⟩
  obtain ⟨t,ht,a,ha,hl⟩ := isCompact_Icc.tendsto_subseq hy
  obtain ⟨b,hb,hn⟩ := h _ (H ∘ a) (hj.comp ha) t ht.1 hl
  have hp : 0 < t := by linarith only [ht.1]
  have hh := ((hl.rpow_const (Or.inl hp.ne')).mul hn).eventually_le_const
    ((hb.trans (le_abs_self _)).trans_lt (lt_add_one _))
  obtain ⟨i,hi⟩ := hh.exists
  exact (h₃ (a i)).not_ge hi

theorem Level.first (m : Level u β μ) (hX : Initial u β X) (hd : 0 ≤ d)
    (hm : Decay u μ X d) :
    ∃ C > (0:ℝ), ∀ k : ℕ, 4 ≤ k → ∀ᶠ i in atTop,
      (k:ℝ)^d * prediction (β i) (X i) (k*u i) ≤ C := by
  obtain ⟨A,hA,ha⟩ := hX.localize
  obtain ⟨B,hB,hb⟩ := hm
  obtain ⟨C,hC,hc⟩ := Detect.transfer Current.bounded_twist hd
  refine ⟨C * (2^d * A + B),by positivity,fun k hk => ?_⟩
  filter_upwards [ha,hb k,m.rows] with i hi hi' hr
  have hu := m.pos i
  have hu' : (0:ℝ) < u i := Nat.cast_pos.mpr hu
  have hL : 2 * (2 * u i) ≤ k * u i := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hk
  have h₁ := (Truncate.prediction_le_high _ _ (by decide : 0 < 128) (hX.cont i)).trans hi.2
  have h₂ : ∀ s, 2*(2*u i) ≤ s → s ≤ k*u i →
      (s:ℝ)^d * mirror (μ i) (X i) s ≤ B * (u i:ℝ)^d := by
    intro s hs hs'
    have he := hi' s (by omega) hs'
    rw [Real.div_rpow (by positivity) hu'.le,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at he
    exact he
  have ht := hc _ _ hr _ _ _ (B * (u i:ℝ)^d) (by omega) hL (hX.cont i) hi.1 (by positivity) h₂
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by positivity) hu'.le,
    Real.mul_rpow (by positivity) hu'.le] at ht
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hu' d)
  rw [mul_right_comm ((k:ℝ)^d)]
  exact ht.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) le_rfl) hC.le).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground
end
