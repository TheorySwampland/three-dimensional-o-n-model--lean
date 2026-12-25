module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Shelf

/-! The condition on the rows of a segment which the common stop uses: one matrix above the current
rows and a bound of the losses, positive/controller.md (4). It holds as long as the kept event has
the posterior probability one half and the low cumulants are small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset MeasureTheory

namespace Report

variable {N : ℕ+} {S : Finset Site} {K : ℕ} {P : Protocol ↥S K} {q : ↥S → SpinConfiguration N → ℝ}
  {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ] {I : Type}
  {pass : I → Record K → SpinConfiguration N → ℝ} {g : ℕ → Record K → SpinConfiguration N → ℝ}
  (h : Keeping P q pass g) (hq : Regular q μ) {i j : Fin N} {R r L : ℕ}

open scoped Classical in
/-- The rows of a group are sheltered at a time: one matrix lies above all their tables since the
start of the segment, and their losses are bounded. -/
def Shelter (Q : ↥S → SpinConfiguration N → ℝ) (A : ℝ) (L R : ℕ) (v : ℝ) (p : ℤ) (e : Fin r)
    (J' : Set ↥S) (start stop : ℕ) (β : ℝ) (k : ℕ) (ξ : Record K) : Prop :=
  let t := fun x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} => (⟨r,x.val⟩ : Ladder.Walk.Entry ↥S)
  let w := fun x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} => groupHeight A L R v x.val
  (∃ U : Matrix {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'}
      {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} ℝ, U.PosSemidef ∧ Schatten.norm (7/2) U ≤ β ∧
      ∀ l : Fin K, l.val ≤ k → start ≤ l.val → l.val ≤ stop →
        Schatten.Below (Endpoint.groupMatrix w t ((h.walk hq).pairTable Q l ξ)) U) ∧
    Schatten.norm (7/2) (∑ l : Fin K, if l.val < k ∧ start ≤ l.val ∧ l.val ≤ stop then
      Endpoint.groupMatrix w t ((h.walk hq).lossTable Q l ξ) else 0) ≤ β

theorem root_le {x β : ℝ} (hx : 0 ≤ x) (h' : x ^ (1/2 : ℝ) ≤ β) : x ≤ β^2 := by
  have h₁ := pow_le_pow_left₀ (Real.rpow_nonneg hx _) h' 2
  rwa [← Real.rpow_natCast,← Real.rpow_mul hx,show (1/2 : ℝ) * ((2:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one] at h₁

open scoped Classical in
/-- The bounds on the pieces give one matrix above the current rows. -/
theorem shelter_current {ν : ProbabilityMeasure (SpinConfiguration N)} (hμ : μ = ν.toMeasure)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (b : I) (hp : ∀ b ξ ω, pass b ξ ω = 0 ∨ pass b ξ ω = 1)
    (hpm : ∀ b ξ, Measurable (pass b ξ)) {A v : ℝ} {p : ℤ} {e : Fin r} {J' : Set ↥S}
    {W : ℕ} {piece : Fin K → ℕ} (hW : ∀ l, piece l < W) {β : ℝ} (ξ : Record K)
    (act : Fin K → Prop) (hgood : ∀ l, act l → 1/2 ≤ P.cond q μ l (g K) ξ)
    (hc : ∀ w : ℕ, ∃ M, Schatten.norm (7/2) M ^ (1/2 : ℝ) ≤ β ∧ ∀ l, act l → piece l = w →
        Schatten.Below (gram (fun F => P.cond q μ l (fun ξ' σ => pass b ξ' σ * F σ) ξ)
          (groupTable A L R v p (scaled i j ν R S)
            (denseMean P q μ l ξ (P.ahead q l (g K) ξ)) e J')) M) :
    ∃ U : Matrix {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'}
      {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} ℝ, U.PosSemidef ∧
        Schatten.norm (7/2) U ≤ 4 * (W * β^2) ∧ ∀ l, act l →
          Schatten.Below (Endpoint.groupMatrix (fun x => groupHeight A L R v x.val)
            (fun x => (⟨r,x.val⟩ : Ladder.Walk.Entry ↥S))
              ((h.walk hq).pairTable (scaled i j ν R S) l ξ)) U := by
  have hQ : ∀ x, Ladder.Walk.Tame μ (scaled i j ν R S x) := by
    subst hμ
    exact tame_scaled hN hij R S
  obtain ⟨U,hU,hU',hU''⟩ := Schatten.pieces_upper (p := 7/2) (W := W) (β := 4 * β^2) (by norm_num)
    (by positivity) (fun l : Fin K => Endpoint.groupMatrix_pos
      (fun x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} => groupHeight A L R v x.val)
      (fun x => (⟨r,x.val⟩ : Ladder.Walk.Entry ↥S)) ((h.walk hq).kernel_pair hQ l ξ)) act piece hW
    fun w => by
      obtain ⟨M,hM,hM'⟩ := hc w
      refine ⟨(4:ℝ) • M,?_,fun l hl hw => ?_⟩
      · rw [Schatten.norm_smul (by norm_num),abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left (root_le (Schatten.norm_nonneg _ _) hM) (by norm_num)
      · refine (group_current h hq hμ hN hij b hp hpm l.isLt.le ξ (hgood l hl)).trans ?_
        rw [Schatten.Below,← smul_sub]
        exact Matrix.PosSemidef.smul (hM' l hl hw) (by norm_num)
  exact ⟨U,hU,hU'.trans (le_of_eq (by ring)),hU''⟩

open scoped Classical in
/-- The bounds on the pieces give a bound of all losses. -/
theorem shelter_lost {ν : ProbabilityMeasure (SpinConfiguration N)} (hμ : μ = ν.toMeasure)
    (hN : 2 ≤ N.val) (hij : i ≠ j) {A v : ℝ} {p : ℤ} {e : Fin r} {J' : Set ↥S}
    {W : ℕ} {piece : Fin K → ℕ} (hW : ∀ l, piece l < W) {β : ℝ} (ξ : Record K)
    (act : Fin K → Prop) [DecidablePred act] (act' : ℕ → Fin K → Prop) [∀ w, DecidablePred (act' w)] (ha : ∀ l, act l → act' (piece l) l)
    (hc : ∀ w : ℕ, Schatten.norm (7/2) (∑ l : Fin K, if act' w l then
        gram (fun F => P.lossMean q μ g (g K) l F ξ) (groupTable A L R v p (scaled i j ν R S)
          (denseMean P q μ (l.val+1) ξ (P.ahead q (l.val+1) (g K) ξ)) e J') else 0) ^ (1/2 : ℝ) ≤ β) :
    Schatten.norm (7/2) (∑ l : Fin K, if act l then Endpoint.groupMatrix
      (fun x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} => groupHeight A L R v x.val)
      (fun x => (⟨r,x.val⟩ : Ladder.Walk.Entry ↥S))
        ((h.walk hq).lossTable (scaled i j ν R S) l ξ) else 0) ≤ 4 * (W * β^2) := by
  have hQ : ∀ x, Ladder.Walk.Tame μ (scaled i j ν R S x) := by
    subst hμ
    exact tame_scaled hN hij R S
  have h₁ (w : ℕ) := hc w
  simp only [← group_losses (A := A) (L := L) (v := v) (p := p) (e := e) (J' := J') h hq hμ hN hij] at h₁
  refine (Schatten.pieces_loss (W := W) (β := β^2) (by norm_num) _ act piece hW fun w => ?_).trans ?_
  · refine (Schatten.norm_part_sum_le (by norm_num) (fun l => Endpoint.groupMatrix_pos _ _
      ((h.walk hq).kernel_loss hQ l ξ)) fun l h₃ => ?_).trans (root_le (Schatten.norm_nonneg _ _) (h₁ w))
    have h₄ := ha l h₃.1
    rwa [h₃.2] at h₄
  · have : 0 ≤ (W:ℝ) * β^2 := by positivity
    linarith

open scoped Classical in
/-- The bounds of the cap shelter the rows as long as the conditions of the cap hold. -/
theorem shelter_of_cap {ν : ProbabilityMeasure (SpinConfiguration N)} (hμ : μ = ν.toMeasure)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (b : I) (hp : ∀ b ξ ω, pass b ξ ω = 0 ∨ pass b ξ ω = 1)
    (hpm : ∀ b ξ, Measurable (pass b ξ)) {A v : ℝ} {p : ℤ} {e : Fin r} {J' : Set ↥S} {start stop : Fin K}
    {W : ℕ} {piece : Fin K → ℕ} (hW : ∀ l, piece l < W) {β : ℝ} (ξ : Record K) (good : ℕ → Prop)
    (hgood : ∀ k, good k → 1/2 ≤ P.cond q μ k (g K) ξ)
    (hc : ∀ w : ℕ,
      let active := fun l : Fin K => start ≤ l ∧ l ≤ stop ∧ piece l = w ∧
        ∀ l' : Fin K, start ≤ l' → l' ≤ l → good l'
      (∃ M, Schatten.norm (7/2) M ^ (1/2 : ℝ) ≤ β ∧ ∀ l, active l →
        Schatten.Below (gram (fun F => P.cond q μ l (fun ξ' σ => pass b ξ' σ * F σ) ξ)
          (groupTable A L R v p (scaled i j ν R S)
            (denseMean P q μ l ξ (P.ahead q l (g K) ξ)) e J')) M) ∧
      Schatten.norm (7/2) (∑ l : Fin K, if active l ∧ good (l.val+1) then
        gram (fun F => P.lossMean q μ g (g K) l F ξ) (groupTable A L R v p (scaled i j ν R S)
          (denseMean P q μ (l.val+1) ξ (P.ahead q (l.val+1) (g K) ξ)) e J') else 0) ^ (1/2 : ℝ) ≤ β)
    {k : ℕ} (hk : ∀ l ≤ k, start.val ≤ l → good l) :
    Shelter h hq (scaled i j ν R S) A L R v p e J' start stop (4 * (W * β^2)) k ξ := by
  have hlive (l l' : Fin K) (hl : l.val ≤ k) (h₁ : start ≤ l') (h₂ : l' ≤ l) : good l' :=
    hk l' ((Fin.le_def.mp h₂).trans hl) h₁
  constructor
  · obtain ⟨U,hU,hU',hU''⟩ := shelter_current h hq hμ hN hij b hp hpm (A := A) (v := v) (p := p) (e := e)
      (J' := J') (L := L) (R := R) (β := β) hW ξ (fun l => l.val ≤ k ∧ start ≤ l ∧ l ≤ stop)
      (fun l hl => hgood l (hk l hl.1 hl.2.1)) fun w => by
        obtain ⟨⟨M,hM,hM'⟩,-⟩ := hc w
        exact ⟨M,hM,fun l hl hw => hM' l ⟨hl.2.1,hl.2.2,hw,fun l' => hlive l l' hl.1⟩⟩
    exact ⟨U,hU,hU',fun l h₁ h₂ h₃ => hU'' l ⟨h₁,h₂,h₃⟩⟩
  · have h₁ := shelter_lost h hq hμ hN hij (A := A) (v := v) (p := p) (e := e) (J' := J') (L := L) (R := R)
      (β := β) hW ξ (fun l => l.val < k ∧ start.val ≤ l.val ∧ l.val ≤ stop.val)
      (fun w l => (start ≤ l ∧ l ≤ stop ∧ piece l = w ∧
        ∀ l' : Fin K, start ≤ l' → l' ≤ l → good l') ∧ good (l.val+1))
      (fun l hl => ⟨⟨hl.2.1,hl.2.2,rfl,fun l' => hlive l l' hl.1.le⟩,
        hk (l.val+1) hl.1 (hl.2.1.trans (Nat.le_succ _))⟩) fun w => (hc w).2
    exact h₁

end Report

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
