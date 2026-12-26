module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Result

/-! A one-slot cumulant is free to update at every level. Its merging cost is exactly one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

open Cumulant.Model (Param frame)

def atSite (x : Site) : Fin 1 → Site := fun _ => x

def field (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R : ℕ) (x : Site) : SpinConfiguration N → ℝ := appellAt i j ν R (atSite x)

def start : State (Fin 1) := initial {block (Fin 1)}

theorem single {P : Param} {s : State (Fin 1)} {J : ℕ}
    (h : Reach (frame P (atSite x) ∅) 0 J start t s) :
    s.blocks = {block (Fin 1)} ∧ (∀ i, s.time i = t) ∧ ∀ i, s.edge i = 0 := by
  induction h with
  | start => exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  | step _ _ hs _ =>
    cases hs with
    | last h _ | merge h _ | split h _ => exact absurd (Subsingleton.elim _ _) h.ne
  | @next t s _ _ _ ih =>
    refine ⟨ih.1,fun i => ?_,ih.2.2⟩
    have hf : State.Free (frame P (atSite x) ∅) (t+1) s i :=
      ⟨block (Fin 1),by rw [ih.1]; simp,full_contains i,Normal.axis 0,.inl ⟨0,rfl⟩,
        fun j hj => False.elim (hj (Subsingleton.elim _ _)),fun _ => .inl (by simp)⟩
    simp only [State.update,ite_eq_left hf]

theorem no_cost {P : Param} {s : State (Fin 1)} {J : ℕ} (M L ρ ε : ℝ)
    (h : Reach (frame P (atSite x) ∅) 0 J start t s) : cost M L ρ ε J t s ≤ 1 := by
  obtain ⟨_,ht,he⟩ := single h
  simp [cost,ht,he]

theorem still (x : Site) (M J : ℕ) (L ε : ℝ) :
    Plan (atSite x) 0 0 0 (fun _ => 1) M L ε J :=
  ⟨fun _ => Nat.zero_le _,fun _ => zero_le_one,fun _ _ => le_rfl,
    fun _ h => False.elim (lt_irrefl 0 h),fun _ h => False.elim (lt_irrefl 0 h),
    fun _ _ h => False.elim (Nat.not_lt_zero _ h),
    fun l _ h => False.elim (Nat.not_lt_zero l (show l < 0 from (mem_filter.mp h).2))⟩

theorem stationary (x : Site) (Z : SpinConfiguration N → ℝ) :
    alt (pending (0 : Fin 1 → ℕ) 0)
        (fun U => sample i j ν Z {block (Fin 1)} (shifted (atSite x) 0 U)) =
      sample i j ν Z {block (Fin 1)} (atSite x) := by simp [pending,alt_empty,shifted_empty]

theorem zone (hn : 15 ≤ n) (ha : p + (w:ℤ)/4 ≤ x 0)
    (hb : x 0 ≤ p + 2*w) (U : Finset (Fin 1)) :
    Past.Zone ((n:ℝ)^20) w p (shifted (atSite x) 0 U) := by
  have hn' : 15 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 4 ≤ (n:ℝ)^20 := by
    exact le_trans (by linarith : 4 ≤ (n:ℝ)) (le_self_pow₀ (by linarith) (by decide))
  have h₂ : 4*((w:ℝ)/(n:ℝ)^20) ≤ w := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
  have h₃ : 4*⌊(w:ℝ)/(n:ℝ)^20⌋₊ ≤ w := by
    exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : (0:ℝ) ≤ w/(n:ℝ)^20))
      (by norm_num : (0:ℝ) ≤ 4)).trans h₂
  have h₄ : ⌈2*(w:ℝ)⌉₊ = 2*w := by exact_mod_cast Nat.ceil_natCast (2*w)
  intro i
  simp only [shifted,Pi.zero_apply,add_zero,ite_self,atSite,h₄]
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
