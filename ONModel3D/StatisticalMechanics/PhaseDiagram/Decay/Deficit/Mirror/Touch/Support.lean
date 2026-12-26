module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch.Link

/-! Continuous clipped readings are supported in the terminal balls. When there is no update, the original center alone suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch

open Finset

open MeasureTheory
open Mirror.Insert (Rule)
open Sheet (Motion Window Incidence)
open Signed (Track)
open Cumulant (Family State Reach Dress)
open Cumulant.Model (move Param)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {R : Rule ι α} {M : Motion R} {hit : ι → Finset κ}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

variable [Fintype κ] {T : Track κ (Choice R)} {P : Param}
  {hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure}
  {s : State κ} {d : Dress κ (SpinConfiguration N) Unit}
  {A τ : ℝ} {n : Normal}

/-- Radius of terminal readings, in lattice units. -/
def radius (P : Param) : ℕ := if P.J = 0 then 0 else 3 * P.d * P.M^P.J

theorem within_ball {p q : ℤ} {r : ℕ} {x : Site} {F : SpinConfiguration N → ℝ}
    (hc : Continuous F) (hf : Measurable[Cumulant.Model.sites (Cumulant.ball x r)] F)
    (hp : p ≤ n.ht x - 2*r) (hq : n.ht x + 2*r ≤ q) : Source.Within n p q F := by
  let S : Finset Site := Icc (fun c => x c - r) (fun c => x c + r)
  have he : (S : Set Site) = Cumulant.ball x r := by
    ext y
    rw [mem_coe, mem_Icc]
    exact ⟨fun h c => abs_le.2 (by have h₁ := h.1 c; have h₂ := h.2 c; dsimp only at *; omega),
      fun h => ⟨fun c => by have := abs_le.1 (h c); dsimp; omega,
        fun c => by have := abs_le.1 (h c); dsimp; omega⟩⟩
  refine ⟨hc,S,by rw [he]; exact Cumulant.Model.dependsOn_of_measurable hf,fun y hy => ?_⟩
  have h := Cumulant.Model.ht_ball n (show y ∈ Cumulant.ball x r by rw [← he]; exact hy)
  exact ⟨hp.trans h.1,h.2.trans hq⟩

/-- The field after the current filter and clipping. -/
def read (S : Signed.Batch κ (SpinConfiguration N) (Choice R) ν.toMeasure)
    (s : State κ) (d : Dress κ (SpinConfiguration N) Unit) (τ : ℝ) (z : Choice R) :=
  Finish.bounded τ (S.height s d) (S.fields d z)

theorem read_home
    (V : (T.batch P i j ν hm).Valid A P.J 0 0 s d)
    (h₀ : P.J = 0 → d = Cumulant.Model.startDress i j (T.x T.origin))
    (hf : ∀ u, ∀ a ∉ T.H, T.x u a = T.x T.origin a)
    (u : Choice R) (k : κ) (hk : some k ∈ Finish.active s.blocks) :
    Measurable[Cumulant.Model.sites (Cumulant.ball (T.x u k) (radius P))]
      ((T.batch P i j ν hm).fields d u (some k)) := by
  by_cases hz : P.J = 0
  · rw [h₀ hz, Signed.Batch.fields, T.initial_eq i j u (hf u)]
    change Measurable[Cumulant.Model.sites (Cumulant.ball (T.x u k) (radius P))]
      (Cumulant.avg (Cumulant.Model.calculus i j ν hm).move (.single 0 1) (amp i j (T.x u k)))
    rw [Cumulant.avg_single (Cumulant.Model.calculus i j ν hm)]
    exact Cumulant.Model.amp_home fun c => by simp
  · obtain ⟨C,hC,hk'⟩ := Finish.mem_active.1 hk
    rw [radius, ite_eq_right hz]
    refine (((V u).entry k).home' ()).mono
      (Cumulant.Model.sites_mono (Cumulant.ball_mono _ (Nat.mul_le_mul_right _ ?_))) le_rfl
    have h₁ := Cumulant.Tower.count_le_load (m := d.count) hk'
    have h₂ : Cumulant.load d.count C ≤ P.d :=
      (single_le_sum (f := Cumulant.load d.count) (fun _ _ => Nat.zero_le _) hC).trans (V u).total
    change 3 * d.count k - 0 ≤ 3 * P.d
    omega

theorem read_within (h : (T.batch P i j ν hm).Good)
    (V : (T.batch P i j ν hm).Valid A P.J 0 0 s d)
    (h₀ : P.J = 0 → d = Cumulant.Model.startDress i j (T.x T.origin))
    (hf : ∀ u, ∀ a ∉ T.H, T.x u a = T.x T.origin a)
    (u : Choice R) (k : κ) (hk : some k ∈ Finish.active s.blocks)
    {p q : ℤ} (hp : p ≤ n.ht (T.x u k) - 2*radius P) (hq : n.ht (T.x u k) + 2*radius P ≤ q) :
    Source.Within n p q (read (T.batch P i j ν hm) s d τ u (some k)) := by
  have hc : Continuous ((T.batch P i j ν hm).fields d u (some k)) :=
    Cumulant.Model.lip_continuous (((V u).entry k).lip_avg (h u) ())
  exact within_ball (continuous_const.max (hc.min continuous_const))
    (Cumulant.clip_measurable (read_home V h₀ hf u k hk) _) hp hq

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch
end
