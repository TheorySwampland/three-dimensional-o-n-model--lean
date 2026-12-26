module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Telescope
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish.Estimate

/-! A bound on ordinary clipped moments at every refinement is sufficient at the terminal level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed

open Finset

open MeasureTheory Cumulant

variable {ι Ω 𝒰 : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable [DecidableEq ι] {S : Batch ι Ω 𝒰 μ} {A : ℝ} {j e e' : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {f g i : ι}

open Finish (Regular Pieces active bounded moment fee)

def Batch.fields (S : Batch ι Ω 𝒰 μ) (D : Dress ι Ω Unit) (u : 𝒰) : Option ι → Ω → ℝ :=
  S.base.readings (S.insertAt u D) ()

def Batch.height (S : Batch ι Ω 𝒰 μ) (s : State ι) (D : Dress ι Ω Unit) (a : Option ι) : ℝ :=
  a.elim 1 (S.base.height s D)

theorem card_active [Fintype ι] {B : Finset (Finset (Option ι))}
    (hn : ∀ C ∈ B, none ∉ C) : #(active B) ≤ Fintype.card ι := by
  have h : active B ⊆ univ.map .some := by
    intro i hi
    obtain ⟨C,hC,hi'⟩ := Finish.mem_active.1 hi
    cases i with
    | none => exact (hn C hC hi').elim
    | some i => exact mem_map_of_mem _ (mem_univ i)
  simpa using card_le_card h

theorem Batch.Valid.pieces [Fintype ι] (V : S.Valid A j e e' s D) :
    Pieces s.blocks :=
  ⟨V.family.disjoint,fun C hC => Cumulant.Tower.nonempty_of_two (V.family.two C hC)⟩

variable [Fintype ι]

theorem Batch.Valid.positive (V : S.Valid A j e e' s D) (h : S.Good) (a : Option ι) :
    0 < S.height s D a := by
  cases a with
  | none => exact one_pos
  | some i => exact (V S.origin).height_pos (h S.origin) i

theorem Batch.Valid.regular (V : S.Valid A j e e' s D) (h : S.Good)
    (hn : ∀ C ∈ s.blocks, none ∉ C) (u : 𝒰) :
    Regular μ (S.fields D u) (S.height s D) (active s.blocks) := by
  refine ⟨fun a _ => (V u).tame (h u) () a, fun a _ => V.positive h a, ?_⟩
  intro a ha
  cases a with
  | none =>
    obtain ⟨C,hC,h₀⟩ := Finish.mem_active.1 ha
    exact (hn C hC h₀).elim
  | some i => exact ((V u).entry i).moment ()

theorem Batch.Valid.charge (V : S.Valid A j e e' s D) :
    |D.coef ()| * (∏ a ∈ active s.blocks, S.height s D a) ≤ A * S.base.weight s := by
  rw [V.pieces.prod]
  exact (V S.origin).budget ()

variable [Fintype 𝒰] [IsProbabilityMeasure μ] {d k : ℕ} {τ b X : ℝ}

/-- A property only of the terminal moments. The same parameters are shared across all
parts of their refinement. -/
def Batch.Clipped (S : Batch ι Ω 𝒰 μ) (s : State ι) (D : Dress ι Ω Unit) (τ X : ℝ) : Prop :=
  ∀ B, Pieces B → active B = active s.blocks →
    |∑ u, S.weight u * ∏ C ∈ B, moment μ (bounded τ (S.height s D) (S.fields D u)) C| ≤
      X * ∏ i ∈ active s.blocks, τ * S.height s D i

theorem Batch.Valid.terminal (V : S.Valid A j e e' s D) (h : S.Good)
    (hn : ∀ C ∈ s.blocks, none ∉ C) (hd : 2 ≤ d) (hm : Fintype.card ι ≤ d)
    (hτ : (1 + (k:ℝ)) * d * 3 ≤ τ) (hw : (∑ u, |S.weight u|) ≤ b)
    (hx : 0 ≤ X) (hc : S.Clipped s D τ X) :
    |S.total s D| ≤ fee d (Fintype.card ι) k τ b X * (A * S.base.weight s) := by
  have he : S.total s D =
      D.coef () * ∑ u, S.weight u * ∏ C ∈ s.blocks, cum μ (S.fields D u) C := by
    rw [total, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [term, value, Fintype.sum_unique, one_mul, mul_left_comm]
    rfl
  have hb : 0 ≤ b := le_trans (sum_nonneg fun _ _ => abs_nonneg _) hw
  have ht : 0 ≤ τ := le_trans (by positivity) hτ
  have hp := Finish.estimate (w := S.weight) (V.regular h hn) V.pieces hd (card_active hn) hm
    hτ hw hx hc (fun i _ => V.positive h i)
  rw [he, abs_mul]
  refine (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left V.charge (Finish.fee_nonneg _ _ _ ht hb hx)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
