module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Opening

/-! Apply the finite word comparison to one retained label at a time.
The filter of pairs makes the estimate uniform over all such labels.
Only the measured endpoints need to belong to the table space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Asymptotics Finset Meet Meet.Weight
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℕ} {a : ℕ → ℝ} {y : ℕ → X} {Z z : ℕ → V}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X V}
    {S : Space Ω V ℝ} {B D m R : ℕ}

structure Label (Λ : Ω → ℝ) (a : ℕ → ℝ) (B : ℕ) where
  time : ℕ
  tone : Ω
  active : Λ tone ≤ B * window a time

namespace Label

variable {Λ : Ω → ℝ}

theorem positive (ha : PositiveScale l a) :
    PositiveScale (comap (time (Λ := Λ) (a := a) (B := B)) l) (a ∘ time) :=
  ⟨tendsto_comap.eventually ha.pos,ha.zero.comp tendsto_comap⟩

end Label

def coordinate (S : Space Ω V ℝ) (a : ℕ → ℝ)
    (v : ℕ → ℕ → FormalMultilinearSeries ℝ X V) (B D : ℕ) (s : Label S.size a B) :=
  (S.read s.tone).compFormalMultilinearSeries (v s.time (depth a D s.time))

def target (S : Space Ω V ℝ) (a : ℕ → ℝ)
    (Z : ℕ → V) (B : ℕ) (s : Label S.size a B) :=
  S.read s.tone (Z s.time)

/-- For one graph cutoff, each scalar expansion may be made at a
different label at every visit. -/
def Single (l : Filter ℕ) (y : ℕ → X) (a : ℕ → ℝ) (Z : ℕ → V) (S : Space Ω V ℝ)
    (v : ℕ → ℕ → FormalMultilinearSeries ℝ X V) : Prop :=
  ∀ B, ∃ L H c : ℝ, 0 ≤ H ∧ 0 < c ∧ ∀ᶠ D in atTop, ∃ A,
    Graph.Opened (comap Label.time l) (y ∘ Label.time) (a ∘ Label.time) (target S a Z B)
      (fun _ => ContinuousLinearMap.id ℝ ℝ) (coordinate S a v B D) A L H c D

theorem uniform (h : (fun s => jet (coordinate S a v B D) m (y ∘ Label.time) s -
    target S a Z B s) =O[comap Label.time l] (fun s => (a s.time)^R)) :
    (fun s => jet (S.layer a v B D) m y s - S.cut a B s (Z s)) =O[l] fun s => a s^R := by
  obtain ⟨K,hK,hb⟩ := h.exists_pos
  let p := fun s => v s (depth a D s)
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_comap.mp hb.bound] with s hs
  have he : jet (S.layer a v B D) m y s = S.cut a B s (jet p m y s) :=
    jet_restrict (S.cut a B) p m y s
  rw [he,← map_sub]
  refine S.mask_bound (mul_nonneg hK.le (norm_nonneg _)) fun t ht => ?_
  let q : Label S.size a B := ⟨s,t,ht⟩
  have hm : jet (coordinate S a v B D) m (y ∘ Label.time) q = S.read t (jet p m y s) := by
    simp only [jet_eq_sum,term,coordinate,ContinuousLinearMap.compFormalMultilinearSeries_apply',
      map_sum,Function.comp_apply]
    rfl
  have hh := hs q rfl
  rw [hm] at hh
  rw [map_sub]
  exact hh

theorem Single.substitution (h : Single l y a Z S v) (ha : PositiveScale l a) :
    Substitution l y a Z (S.cut a) (S.layer a v) := by
  intro B R
  have hp : Prediction (comap Label.time l) (y ∘ Label.time) (a ∘ Label.time) (target S a Z B)
      (fun _ _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => coordinate S a v B) :=
    Graph.of_slots (Label.positive ha) fun _ => h B
  filter_upwards [hp.substitution (Label.positive ha) 0 R] with D hD
  filter_upwards [hD] with m hm
  exact uniform (S := S) (v := v) (y := y) (Z := Z) (B := B) (R := R) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
