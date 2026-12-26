module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Region

/-! One extra unit of radius covers the shifted target in the reflected copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant
open Cumulant.Model (sites Param IsFace Apart kernel)
open Mirror.Merge (radius Reads Levels)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {p : ℤ} {P : Param} {l r k q : ℕ} {i : ι} {D : Finset ι}

def enlarge (P : Param) : Param := { P with d := P.d + 1 }

theorem fits_enlarge (h : P.Fits) (hs : 24*(P.d+1) ≤ P.M) : (enlarge P).Fits :=
  ⟨Nat.succ_pos _,h.K,h.three,h.order,hs,h.L,h.β,h.ρ,h.ε,h.one,h.norm,h.gain⟩

theorem radius_enlarge (h : P.Fits) (hr : r ≤ l) :
    radius P l + P.M^r ≤ radius (enlarge P) l := by
  have h₁ := Nat.pow_le_pow_right (show 0 < P.M by have := h.three; omega) hr
  simp only [radius,enlarge,Nat.mul_succ,Nat.add_mul]
  omega

omit [DecidableEq ι] in
theorem Zone.ball (h : Zone P.M P.L p x) (hp : (enlarge P).Fits) (he : P.ε ≤ 1/4)
    (hj : Levels P.M P.L P.J) (hl : l ∈ Icc 1 P.J) (i : ι) :
    Cumulant.ball (x i) (radius (enlarge P) l) ⊆ {y : Site | p ≤ y 0} := by
  have hm : Mirror.Merge.room (enlarge P) l ≤ ⌊P.L/P.M⌋₊ :=
    Nat.le_floor (Levels.room_le (P := enlarge P) hj hp he hl)
  have hc : radius (enlarge P) l ≤ ⌊P.L/P.M⌋₊ := by
    unfold Mirror.Merge.room at hm
    omega
  intro y hy
  have ha := h i
  have hb := abs_le.mp (hy 0)
  change p ≤ y 0
  omega

def left : ι ↪ Option (ι ⊕ ι) := Function.Embedding.inl.trans .some
def right : ι ↪ Option (ι ⊕ ι) := Function.Embedding.inr.trans .some

def others (i : ι) (D : Finset ι) : Finset (Option (ι ⊕ ι)) :=
  D.map left ∪ (insert i D).map right

theorem other_disjoint : Disjoint (D.map left) ((insert i D).map right) := by
  refine disjoint_left.mpr fun j hj hk => ?_
  obtain ⟨a,_,rfl⟩ := mem_map.mp hj
  obtain ⟨b,_,hb⟩ := mem_map.mp hk
  exact Sum.inr_ne_inl (Option.some.inj hb)

theorem not_left (hi : i ∉ D) : left i ∉ others i D := by
  intro h
  rcases mem_union.mp h with he|he
  · exact hi (by simpa using he)
  obtain ⟨a,_,ha⟩ := mem_map.mp he
  exact Sum.inr_ne_inl (Option.some.inj ha)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
