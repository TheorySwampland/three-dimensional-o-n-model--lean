module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Band
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Shelter

/-! Predictability of the cap and the low-order tests. Only the prefix of each segment already
read is used, including its last loss after the final step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report Ladder
open scoped Classical

variable {N : ℕ+} {S : Finset Site} {K : ℕ} {P : Protocol ↥S K}
  {q : ↥S → SpinConfiguration N → ℝ} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {I : Type} {pass : I → Record K → SpinConfiguration N → ℝ}
  {g : ℕ → Record K → SpinConfiguration N → ℝ} (h : Keeping P q pass g) (hq : Regular q μ)

private theorem known_group {Y : Type} [Fintype Y] [DecidableEq Y]
    (M B : Fin K → Record K → Matrix Y Y ℝ) (hM : ∀ l, Known l.val (M l))
    (hB : ∀ l, Known (l.val+1) (B l)) (start stop : ℕ) (β : ℝ) (k : ℕ) :
    Known k (fun ξ => (∃ U : Matrix Y Y ℝ, U.PosSemidef ∧ Schatten.norm (7/2) U ≤ β ∧
      ∀ l : Fin K, l.val ≤ k → start ≤ l.val → l.val ≤ stop → Schatten.Below (M l ξ) U) ∧
      Schatten.norm (7/2) (∑ l : Fin K, if l.val < k ∧ start ≤ l.val ∧ l.val ≤ stop then
        B l ξ else 0) ≤ β) := by
  intro ξ η hs
  have h₁ : (∑ l : Fin K, if l.val < k ∧ start ≤ l.val ∧ l.val ≤ stop then B l ξ else 0) =
      ∑ l : Fin K, if l.val < k ∧ start ≤ l.val ∧ l.val ≤ stop then B l η else 0 := by
    refine sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · exact hB l ξ η (hs.mono hl.1)
    · rfl
  dsimp only
  rw [h₁]
  refine propext (and_congr_left fun _ => exists_congr fun U => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun l => imp_congr_right fun hl => ?_)
  rw [hM l ξ η (hs.mono hl)]

/-- The predicate that one common upper bound and one loss bound have held for a group to date. -/
theorem known_shelter (Q : ↥S → SpinConfiguration N → ℝ) (A : ℝ) (L R : ℕ) (v : ℝ) (p : ℤ)
    {r : ℕ} (e : Fin r) (J' : Set ↥S) (start stop : ℕ) (β : ℝ) (k : ℕ) :
    Known k (Shelter h hq Q A L R v p e J' start stop β k) := by
  let t := fun x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} => (⟨r,x.val⟩ : Walk.Entry ↥S)
  let w := fun x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} => groupHeight A L R v x.val
  exact known_group
    (fun l ξ => Endpoint.groupMatrix w t ((h.walk hq).pairTable Q l ξ))
    (fun l ξ => Endpoint.groupMatrix w t ((h.walk hq).lossTable Q l ξ))
    (fun l => ((h.walk hq).known_pair Q l).comp (Endpoint.groupMatrix w t))
    (fun l => ((h.walk hq).known_loss Q l).comp (Endpoint.groupMatrix w t))
    start stop β k

omit [IsProbabilityMeasure μ] in
theorem known_dense (P : Protocol ↥S K) (q : ↥S → SpinConfiguration N → ℝ)
    (μ : Measure (SpinConfiguration N)) (G : Record K → SpinConfiguration N → ℝ) (k : ℕ) :
    Known k (fun ξ => denseMean P q μ k ξ (P.ahead q k G ξ)) := by
  intro ξ η h
  have h₁ : P.ahead q k G ξ = P.ahead q k G η :=
    funext fun ω => Screen.known_ahead P q G ω ξ η h
  funext F
  simp only [denseMean,h₁,P.known_cond ξ η h]

/-- Number of pieces in a segment, rounded upwards with a strict margin. -/
def pieces (D : ℝ) (r : ℕ) := ⌊(r:ℝ)^D⌋₊ + 1

/-- The cap for a whole group, after summing over its pieces. -/
def roof (D : ℝ) (r : ℕ) (u : ℝ) :=
  4 * (pieces D r * ((r:ℝ) ^ (-(0.03 * (r:ℝ))) * u ^ (1/1000 : ℝ)) ^ 2)

theorem roof_pos (D : ℝ) {r : ℕ} (hr : 0 < r) {u : ℝ} (hu : 0 < u) : 0 < roof D r u := by
  unfold roof pieces
  positivity

variable {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {R L J : ℕ} {A : ℝ}
  (𝒯 : Test i j ν R L J A P I)

theorem test_measurable (b : I) (ξ : Record K) : Measurable (𝒯.pass b ξ) :=
  fun _ h₁ => (𝒯.measurable b ξ h₁).1

/-- All the segments are checked up to the latest report they could use. -/
def Fence (h : Keeping P (signal i j S) 𝒯.pass g)
    (hq : Regular (signal i j S) ν.toMeasure) (D v : ℝ) (k : ℕ) (ξ : Record K) : Prop :=
  ∀ b, ∀ (e : Fin (𝒯.order b)) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 →
    Shelter h hq (scaled i j ν R S) A L R v (𝒯.mirror b) e (band S t u R)
      (𝒯.start b) (𝒯.stop b) (roof D (𝒯.order b) u) (min k ((𝒯.stop b).val+1)) ξ

theorem known_fence (h : Keeping P (signal i j S) 𝒯.pass g)
    (hq : Regular (signal i j S) ν.toMeasure) (D v : ℝ) (k : ℕ) :
    Known k (Fence 𝒯 h hq D v k) := by
  intro ξ η hs
  unfold Fence
  refine propext (forall_congr' fun b => forall_congr' fun e => forall_congr' fun t =>
    forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun _ => ?_)
  exact iff_of_eq (known_shelter h hq _ _ _ _ _ _ _ _ _ _ _ _ ξ η (hs.mono (min_le_left _ _)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
