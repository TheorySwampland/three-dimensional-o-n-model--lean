module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch.Support

/-! Shifting a retained label commutes with its common averaging filter and its clipping threshold. -/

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

variable [DecidableEq α]

omit [Fintype κ] in
theorem Link.stationary (h : Link M hit T) (z : ι → α) {k : κ} (hk : k ∉ T.H) :
    vector M (Touch.legs hit) z (some k) = 0 := by
  refine vector_none (fun l he => hk (h.subset l ?_)) _
  exact (mem_map' .some).1 he

omit [Fintype κ] in
theorem Link.position (h : Link M hit T) (hf : ∀ u, ∀ a ∉ T.H, T.x u a = T.x T.origin a)
    (u : Choice R) (k : κ) : T.x u k = T.x T.origin k + vector M (Touch.legs hit) u.val (some k) := by
  by_cases hk : k ∈ T.H
  · exact h.move u k hk
  · rw [h.stationary _ hk,add_zero,hf _ _ hk]

omit [Fintype κ] in
theorem Link.fields (h : Link M hit T) (d : Dress κ (SpinConfiguration N) Unit)
    (u : Choice R) (k : Option κ) (σ : SpinConfiguration N) :
    (T.batch P i j ν hm).fields d u k σ = (T.batch P i j ν hm).fields d T.origin k
      (Cumulant.Model.move (vector M (Touch.legs hit) u.val k) σ) := by
  cases k with
  | none => rfl
  | some k =>
    change Cumulant.avg Cumulant.Model.move (d.filter k)
        (if k ∈ T.H then amp i j (T.x u k) else d.read () k) σ =
      Cumulant.avg Cumulant.Model.move (d.filter k)
        (if k ∈ T.H then amp i j (T.x T.origin k) else d.read () k)
          (Cumulant.Model.move (vector M (Touch.legs hit) u.val (some k)) σ)
    by_cases hk : k ∈ T.H
    · rw [ite_eq_left hk, ite_eq_left hk, h.move u k hk]
      refine sum_congr rfl fun z _ => ?_
      simp only [amp, Cumulant.Model.move, add_right_comm (T.x T.origin k) _ z]
    · rw [ite_eq_right hk, ite_eq_right hk, h.stationary _ hk,
        show Cumulant.Model.move 0 σ = σ from funext fun x => congrArg σ (add_zero x)]

omit [Fintype κ] in
theorem Link.read (h : Link M hit T) (s : State κ) (d : Dress κ (SpinConfiguration N) Unit)
    (τ : ℝ) (u : Choice R) :
    Touch.read (T.batch P i j ν hm) s d τ u =
      travel M (Touch.legs hit) (Touch.read (T.batch P i j ν hm) s d τ T.origin) u.val := by
  funext k σ
  unfold Touch.read travel Finish.bounded Cumulant.clip
  rw [h.fields d u k σ]

theorem Link.bound (h : Link M hit T) (hg : (T.batch P i j ν hm).Good)
    (V : (T.batch P i j ν hm).Valid A P.J 0 0 s d) (ht : 0 ≤ τ)
    (u : Choice R) (k : Option κ) (σ : SpinConfiguration N) :
    |travel M (Touch.legs hit) (Touch.read (T.batch P i j ν hm) s d τ T.origin) u.val k σ| ≤
      τ * (T.batch P i j ν hm).height s d k := by
  rw [← h.read s d τ u]
  exact Cumulant.abs_clip_le_cut (mul_nonneg ht (V.positive hg k).le) _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch
end
