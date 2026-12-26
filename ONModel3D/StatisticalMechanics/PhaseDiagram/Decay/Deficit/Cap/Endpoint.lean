module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Variation

/-! Use the deterministic bound on the endpoint of a piece to project the frozen
table simultaneously at all earlier times, including its loss term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report Schatten

open Table.Partition (size size_nonneg)

variable {N : ℕ+} {S : Finset Site} {K r : ℕ}

namespace Trial

/-- Moment bound on both contributions from frozen readings. -/
def Projection (c : ℝ) : Prop :=
  ∀ {N : ℕ+} {S : Finset Site} {K r : ℕ} {T : Trial N S K r} {a δ : ℝ} (s : T.Slice a δ)
    {n : Type} [Fintype n] [DecidableEq n] (Z : Record K → n → SpinConfiguration N → ℝ),
    (∀ ξ i, Ladder.Walk.Tame T.μ (Z ξ i)) →
    (∀ ξ, ∀ k ∈ s.inside ξ, ∀ η, Same k ξ η → Z η = Z ξ) →
    ∃ C : Record K → Matrix n n ℝ,
      (∀ ξ, Fixed T.P T.q T.μ T.ζ T.g Z ξ (s.inside ξ) (C ξ)) ∧
      T.tree.mixed 2000 (7/2) C ≤ c * T.tree.mixed 2000 (7/2)
        (fun ξ => T.gramAt (s.hi ξ) ξ (Z ξ))

theorem projection_exists : ∃ c ≥ (0:ℝ), Projection c := by
  obtain ⟨c,hc,h⟩ := project_fixed (p := 2000) (by norm_num)
  refine ⟨c,hc,?_⟩
  intro N S K r T a δ s n _ _ Z hz hk
  have he : Cut T.tree K s.hi :=
    ⟨fun ξ => (s.last.le ξ).trans T.H_le,s.last.agree⟩
  refine h T.keep T.sig T.reg () T.meas T.indicator he s.inside Z hz ?_ ?_
  · exact fun ξ _ hj => mem_range.mpr ((mem_Ico.mp hj).2.trans_le (he.le ξ))
  exact fun ξ k hj => ⟨(mem_Ico.mp hj).2.le,hk ξ k hj⟩

namespace Slice

variable {T : Trial N S K r} {a δ d c y : ℝ} (s : T.Slice a δ) {ξ : Record K}
    {e : Fin r} {B : Finset (Fin r)} {z : Index T.R}

theorem first_size (h : s.ready ξ) (e : Fin r) (z : Index T.R) (B : Finset (Fin r)) (hB : #B ≤ 3) :
    size (T.M e (T.region z) B (s.lo ξ) ξ) ≤ a * factor e (Index.width z ^ (1/200:ℝ)) B := by
  have h₁ := (s.valid h (s.lo_mem ξ)).2.2 e (Index.left z) _ (Index.ge z) (Index.le z) B hB
  have ha : 0 ≤ a := by
    have h₂ := (s.valid h (s.lo_mem ξ)).2.2 e 0 1 T.width_one le_rfl B hB
    have h₃ : factor e 1 B = 1 := by unfold factor; simp
    rw [Real.one_rpow,h₃,mul_one] at h₂
    exact (size_nonneg _).trans h₂
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (factor_rpow _ _ (Index.pos z) (Index.le z) (by norm_num)) ha)

/-- Shift between endpoints without probabilistic exceptional sets. -/
theorem end_shift (h : s.ready ξ) (e : Fin r) (z : Index T.R)
    (ha : 1 ≤ a) (hd : 0 < d) (hstep : 2*δ*a ≤ d^2)
    (hs : 100000*d*a^4 ≤ (r:ℝ)⁻¹ ^ 3) :
    Shift T.Q (T.position e (T.region z)) e (Index.width z ^ (1/200:ℝ))
      (fun _ : Unit => T.E (s.hi ξ) ξ) (fun _ => T.E (s.lo ξ) ξ) := by
  have hz := Index.pos z
  refine T.shift (k := fun _ : Unit => s.hi ξ) (s.valid h (s.lo_mem ξ)).1
    (fun _ => (s.valid h (s.hi_mem ξ)).1) ha (by positivity) hd.le hs (s.first_size h e z)
    (fun B hB => ?_)
  exact (Major.const _).mono (s.diff_le h e hB z hd.le hstep)

open scoped Classical in
/-- A piece starting after a failure uses zero readings for projection. -/
def read (e : Fin r) (z : Index T.R) (B : Finset (Fin r)) (ξ : Record K) :
    (↥B → ↥S) → SpinConfiguration N → ℝ :=
  if s.ready ξ then T.Z (T.E (s.lo ξ) ξ) e (T.region z) B else fun _ _ => 0

theorem read_tame (e : Fin r) (z : Index T.R) (B : Finset (Fin r)) (ξ : Record K) (i) :
    Ladder.Walk.Tame T.μ (s.read e z B ξ i) := by
  unfold read
  split_ifs
  · exact T.tame_Z _ _ _ _ _
  exact Ladder.Walk.Tame.const _

theorem read_known (e : Fin r) (z : Index T.R) (B : Finset (Fin r)) (ξ : Record K)
    (k) (hk : k ∈ s.inside ξ) (η : Record K) (he : Same k ξ η) :
    s.read e z B η = s.read e z B ξ := by
  classical
  have h₁ := he.mono (mem_Ico.mp hk).1
  have ha := s.first.agree (s.lo ξ) ξ η h₁ le_rfl
  unfold read ready
  refine ite_congr ?_ (fun _ => ?_) (fun _ => rfl)
  · rw [ha]
    exact (T.live_known a _ ξ η h₁).symm
  rw [ha,T.knowE _ ξ η h₁]

theorem read_bound (e : Fin r) (z : Index T.R) (B : Finset (Fin r))
    (ha : 1 ≤ a) (hd : 0 < d) (hstep : 2*δ*a ≤ d^2) (hs : 100000*d*a^4 ≤ (r:ℝ)⁻¹ ^ 3)
    (ξ : Record K) :
    Schatten.norm (7/2) (T.gramAt (s.hi ξ) ξ (s.read e z B ξ)) ≤
      (2^r * baseSize r * factor e (Index.width z ^ (1/200:ℝ)) B)^2 := by
  have hz := Index.pos z
  unfold read
  split_ifs with h
  · have h₁ := s.valid h (s.hi_mem ξ)
    have h₂ := T.end_bound h₁.1 h₁.2.1 e (Index.left z) (Index.ge z) (Index.le z)
      (Real.rpow_le_rpow_of_exponent_ge hz (Index.le z) (by norm_num : (1/200:ℝ) ≤ 1/50))
      (s.end_shift h e z ha hd hstep hs) B
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff] at h₂
    exact h₂.2
  have he : T.gramAt (s.hi ξ) ξ (fun _ : ↥B → ↥S => fun _ => 0) = 0 := by
    ext
    simp only [gramAt,frame,gram,Matrix.of_apply,mul_zero,Protocol.cond_const T.reg,Matrix.zero_apply]
  rw [he,Schatten.norm_zero (by norm_num)]
  exact sq_nonneg _

end Slice
end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
