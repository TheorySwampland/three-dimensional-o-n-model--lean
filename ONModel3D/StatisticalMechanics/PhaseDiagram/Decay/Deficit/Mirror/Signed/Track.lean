module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Telescope
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Error
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Region

/-! The physical exposures of the signed parameter share a single history at the auxiliary positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed

open Finset

open MeasureTheory

/-- The auxiliary positions are independent of the parameter. A retained pair of
endpoints can share a strip even when its common displacement is nonzero. -/
structure Track (ι 𝒰 : Type) where
  x : 𝒰 → ι → Site
  y : ι → Site
  L : 𝒰 → ι → List (Finset ι)
  H : Finset ι
  origin : 𝒰
  weight : 𝒰 → ℝ

open Cumulant (initial Reach Near State cost Family Dress value branch)
open Cumulant.Model (Param Input)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {ι 𝒰 : Type} [Fintype ι] [DecidableEq ι] {P : Param} {T : Track ι 𝒰}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure}
  {D : Finset (Finset (Option ι))} {β C : ℝ}

/-- The base tower uses virtual positions. Every term uses its own physical frame. -/
def Track.batch (T : Track ι 𝒰) (P : Param) (i j : Fin N)
    (ν : ProbabilityMeasure (SpinConfiguration N))
    (hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure) :
    Batch ι (SpinConfiguration N) 𝒰 ν.toMeasure where
  base := Cumulant.Model.tower P i j ν hm T.y ∅ (fun _ => 0)
  frame u := Merge.frame P (T.x u) (T.L u)
  retain := T.H
  start u k := amp i j (T.x u k)
  weight := T.weight
  origin := T.origin

structure Track.Setup (T : Track ι 𝒰) (P : Param) : Prop where
  groups : ∀ u, Merge.Groups P (T.x u) (T.L u)
  align : ∀ u, Merge.Aligned P (T.x u) T.y (T.L u)
  fixed : ∀ u, ∀ a ∉ T.H, T.x u a = T.x T.origin a
  separate : ∀ l ∈ Icc 1 P.J, ∀ a ∈ T.H, ∀ b, a ≠ b →
    ¬ Near ((P.M:ℝ)^l) (T.y a) (T.y b)

omit [Fintype ι] [DecidableEq ι] in
theorem not_near_symm {x y : Site} {r : ℝ} (h : ¬ Near r x y) : ¬ Near r y x := by
  intro h'
  apply h
  intro c
  simpa only [Int.cast_sub, abs_sub_comm] using h' c

theorem Track.Setup.common (h : T.Setup P)
    (hr : IsReflectionPositiveState ν.toMeasure) (hP : P.Fits) (I : Input β i j ν C P)
    (hd : Fintype.card ι ≤ P.d) (hb : (1 + 4 * (P.K:ℝ))^3 * Merge.mass P.K ≤ 1 + P.Λ)
    (hn : ∀ B ∈ D, none ∉ B) :
    (T.batch P i j ν hm).Common (initial D) := by
  refine ⟨fun u => (h.groups u).good hr hP I hd hb, ?_, ?_⟩
  · intro t s _ ht B a b hc
    have hl : t+1 ∈ Icc 1 P.J := mem_Icc.2 ⟨Nat.succ_pos _,ht⟩
    exact ⟨fun ha => h.separate _ hl a ha b hc.ne hc.near,
      fun hb => not_near_symm (h.separate _ hl b hb a hc.ne.symm) hc.near,
      fun u => ((h.align u).close_iff (Nat.succ_pos t) ht s B a b).2 hc⟩
  · rintro t s he ht a ⟨B,hB,ha,hf⟩
    exact ⟨B,hB,ha,fun u => ((h.align u).free_iff (Nat.succ_pos t) ht
      (Cumulant.Count.none_reach hn he B hB)).2 hf⟩

omit [Fintype ι] in
theorem Track.initial_eq (T : Track ι 𝒰) (i j : Fin N) (u : 𝒰)
    (h : ∀ a ∉ T.H, T.x u a = T.x T.origin a) :
    (T.batch P i j ν hm).insertAt u (Cumulant.Model.startDress i j (T.x T.origin)) =
      Cumulant.Model.startDress i j (T.x u) := by
  unfold Batch.insertAt Cumulant.Model.startDress
  congr 1
  funext t a
  by_cases ha : a ∈ T.H
  · simp [batch, ha]
  · simp [batch, ha, h a ha]

theorem Track.Setup.start (h : T.Setup P) (I : Input β i j ν C P) (hP : P.Fits)
    (hs : IsSpinSymmetric ν)
    (h₀ : ∀ v, link ν.toMeasure (amp i j v) (amp i j v) ≤ C * P.size 0 ^ 2)
    (hD : Family D) (hc : ∀ a, ∃ B ∈ D, some a ∈ B) (hl : ∑ B ∈ D, #B ≤ P.d) :
    (T.batch P i j ν hm).Valid (P.Λ ^ Fintype.card ι) 0 0 0 (initial D)
      (Cumulant.Model.startDress i j (T.x T.origin)) := by
  intro u
  rw [T.initial_eq i j u (h.fixed u)]
  exact Merge.start (L := T.L u) I hP hs h₀ hD hc hl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
