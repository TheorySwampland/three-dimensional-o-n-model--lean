module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch.Space

/-! Support of the translated clipped readings and the gain at the last level of the shared tower. -/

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

variable [DecidableEq α] {L U : ι → ℤ} {r : ℕ} {D : Finset (Finset (Option κ))}

theorem Space.fits (h : Space M hit T n L U r) (hlink : Link M hit T) (hr : radius P ≤ r)
    (hs : T.Setup P) (hg : (T.batch P i j ν hm).Good)
    (V : (T.batch P i j ν hm).Valid A P.J 0 0 s d)
    (h₀ : P.J = 0 → d = Cumulant.Model.startDress i j (T.x T.origin))
    (hd : none ∉ Finish.active s.blocks) (ht : 0 ≤ τ) :
    Sheet.Fits M (legs hit) (Finish.active s.blocks) (window T n L U r) n
      (travel M (legs hit) (read (T.batch P i j ν hm) s d τ T.origin))
      (read (T.batch P i j ν hm) s d τ T.origin)
      (fun k => τ * (T.batch P i j ν hm).height s d k) := by
  refine ⟨placed M (legs_disjoint hlink.disjoint) _ _, h.clear hd, ?_,?_,?_,?_⟩
  · rintro z hz (_ | k) hk
    · exact (hd hk).elim
    · rw [← hlink.read s d τ ⟨z,hz⟩]
      refine read_within hg V h₀ hs.fixed _ _ hk ?_ ?_ <;>
        simp only [window,Option.elim_some,point,dite_eq_left hz] <;> omega
  · intro l k hk hkl
    obtain ⟨k,hk',rfl⟩ := mem_map.1 hkl
    obtain ⟨h₁,h₂⟩ := h.contain l k hk'
    refine read_within hg V h₀ hs.fixed _ _ hk ?_ ?_ <;> simp only [window] <;> omega
  · exact fun z hz k _ => hlink.bound hg V ht ⟨z,hz⟩ k
  · exact fun k _ _ => Cumulant.abs_clip_le_cut (mul_nonneg ht (V.positive hg k).le) _ _

theorem Space.clipped [Zero α] (h : Space M hit T n L U r) (hlink : Link M hit T)
    (hw : ∀ u, T.weight u = ∏ l, R.weight l (u.val l)) (hr : radius P ≤ r)
    (hrp : IsReflectionPositiveState ν.toMeasure) (hn : Source.Steep ν n)
    (hs : T.Setup P) (hg : (T.batch P i j ν hm).Good)
    (hD : Family D) (hc : ∀ a, ∃ B ∈ D, some a ∈ B) (hnone : ∀ B ∈ D, none ∉ B)
    (he : Reach (Cumulant.Model.frame P T.y ∅) 0 P.J (Cumulant.initial D) P.J s)
    (V : (T.batch P i j ν hm).Valid A P.J 0 0 s d)
    (h₀ : P.J = 0 → d = Cumulant.Model.startDress i j (T.x T.origin))
    (ht : 0 ≤ τ) :
    (T.batch P i j ν hm).Clipped s d τ (Insert.price R univ) := by
  have hd : none ∉ Finish.active s.blocks := by
    intro hn'
    obtain ⟨B,hB,hh⟩ := Finish.mem_active.1 hn'
    exact Cumulant.Count.none_reach hnone he B hB hh
  intro B hB hB'
  have hv := (h.fits hlink hr hs hg V h₀ hd ht).result hrp hn T.origin.property
    (hlink.legs (hs.stay hD hc he)) hB hB'
  refine le_trans (le_of_eq (congrArg abs ?_)) hv
  rw [← sum_attach (Fintype.piFinset R.nodes)]
  refine sum_congr rfl fun u _ => ?_
  rw [← hw u]
  exact congrArg (T.weight u * ·) (prod_congr rfl fun C _ =>
    congrArg (fun Y => Finish.moment ν.toMeasure Y C) (hlink.read s d τ u))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch
end
