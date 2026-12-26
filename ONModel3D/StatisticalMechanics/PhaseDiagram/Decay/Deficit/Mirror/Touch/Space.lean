module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch.Travel

/-! Spatial separation of the retained labels at the terminal scale. Each interval is padded by the support of its current filter. -/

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

variable {T : Track κ (Choice R)} {n : Normal} {L U : ι → ℤ} {r : ℕ}

structure Space (M : Motion R) (hit : ι → Finset κ) (T : Track κ (Choice R))
    (n : Normal) (L U : ι → ℤ) (r : ℕ) : Prop where
  order : ∀ i, 0 < M.order i
  size : ∀ i, Source.gain * M.radius i ≤ M.gap i
  pos : ∀ i, 0 < M.gap i
  interval : ∀ i, L i ≤ U i
  contain : ∀ i, ∀ k ∈ hit i, L i ≤ n.ht (T.x T.origin k) ∧ n.ht (T.x T.origin k) ≤ U i
  disjoint : ∀ i j, i ≠ j →
    U i + M.gap i + 4*r ≤ L j - M.gap j ∨ U j + M.gap j + 4*r ≤ L i - M.gap i
  apart : ∀ z, ∀ i, ∀ k ∉ hit i,
    n.ht (T.x z k) + 4*r ≤ L i - M.gap i ∨ U i + M.gap i + 4*r ≤ n.ht (T.x z k)

variable [DecidableEq α]

def point (T : Track κ (Choice R)) (z : ι → α) : κ → Site :=
  if hz : z ∈ Fintype.piFinset R.nodes then T.x ⟨z,hz⟩ else T.x T.origin

omit [DecidableEq κ] in
theorem point_eq (T : Track κ (Choice R)) (z : Choice R) : point T z.val = T.x z := by
  rw [point,dite_eq_left z.property]

def window (T : Track κ (Choice R)) (n : Normal) (L U : ι → ℤ) (r : ℕ) :
    Window ι (Option κ) α where
  u i := L i - 2*r
  v i := U i + 2*r
  p z k := k.elim 0 fun k => n.ht (point T z k) - 2*r
  q z k := k.elim 0 fun k => n.ht (point T z k) + 2*r

omit [DecidableEq κ] in
theorem Space.clear (h : Space M hit T n L U r) {D : Finset (Option κ)} (hd : none ∉ D) :
    Sheet.Clear M (legs hit) D (window T n L U r) := by
  refine ⟨h.order,h.size,h.pos,?_,?_,?_⟩
  · intro i
    have := h.interval i
    simp only [window]
    omega
  · intro i j hij
    have := h.disjoint i j hij
    simp only [window]
    omega
  · rintro z hz i (_ | k) hk ht
    · exact (hd hk).elim
    · have h₁ := h.apart ⟨z,hz⟩ i k (fun he => ht (mem_map_of_mem _ he))
      simp only [window,Option.elim_some,point,dite_eq_left hz]
      omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch
end
