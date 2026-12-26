module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Interpolate

/-! Both orientations of a mark on the third cumulant, before the first
report. The half power in the square norm yields nine twentieths in the
fourth norm after summing the diameter scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero

open Finset MeasureTheory Ladder
open Cumulant.Count (glue)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R : ℕ} {ρ C G s w : ℝ}

private def pair {V : Type} (p : V × V) (l : {l : Fin 3 // l ≠ 0}) : V :=
  if l.val = 1 then p.1 else p.2

private theorem pair_injective {V : Type} : Function.Injective (pair (V := V)) :=
  fun _ _ h => Prod.ext (congrFun h ⟨1,by decide⟩) (congrFun h ⟨2,by decide⟩)

private theorem from_pair {V : Type} (x : V) (p : V × V) :
    glue (0 : Fin 3) x (pair p) = ![x,p.1,p.2] := by
  funext l
  fin_cases l <;> rfl

theorem Estimate.cubic (h : Estimate i j ν R ρ C) (hs : s ≤ 1) (hw : 1/R ≤ w) (hw' : w ≤ 1)
    (hG : ∑ k ∈ range (Nat.log 2 R + 1), ((2:ℝ)^k)^(-(1/20):ℝ) ≤ G)
    (b : Fin 3) (I : Joint.Mark R) (P : SiteIn s w R → SiteIn s w R × SiteIn s w R → Prop)
    (hp : ∀ x p, P x p → Lift.test (I.label s w) (![x,p.1,p.2] b)) :
    Schatten.norm 4 (Ladder.Low.keep P (three i j ν R s w)) ≤ C * G * w^(1/1000:ℝ) * I.size^(9/20:ℝ) := by
  have hR : (0:ℝ) < R := by exact_mod_cast h.radius
  have hw₀ := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/R) hw
  have hC := zero_lt_one.trans_le h.constant
  let M := part i j ν R (0 : Fin 3) (pair (V := SiteIn s w R))
  have he : three i j ν R s w = ∑ k ∈ range (Nat.log 2 R + 1), M k := by
    unfold M
    rw [sum_part]
    simp only [three,from_pair]
  rw [he, Ladder.Low.keep_sum]
  refine (Schatten.norm_sum_le (by norm_num) _ _).trans
    (sum_diameter hG hC.le hw₀.le I.size_pos.le fun k hk => ?_)
  have hh := h.square (by decide : 2 ≤ 3) le_rfl hk (a := 0) pair_injective b I P
    fun x p h' => by rw [from_pair]; exact hp x p h'
  refine cubic_le (Schatten.norm_nonneg _ _) hC hw₀ hw' I.size_pos
    (one_le_pow₀ one_le_two) h.rate ?_ ((Schatten.norm_four_le_two _).trans hh)
  refine h.fourth hs hw hw' (by decide : 2 ≤ 3) le_rfl hk (a := 0) pair_injective _ ?_
  intro x p
  change |Ladder.Low.keep P (M k) x p| ≤ |M k x p|
  rw [Ladder.Low.keep, Matrix.of_apply]
  split <;> simp

/-- The zero-field term of the initial third cumulant in the two orientations
required by `Ladder.Low.startThree`. -/
theorem Estimate.three_le (h : Estimate i j ν R ρ C) (hs : s ≤ 1) (hw : 1/R ≤ w) (hw' : w ≤ 1)
    (hG : ∑ k ∈ range (Nat.log 2 R + 1), ((2:ℝ)^k)^(-(1/20):ℝ) ≤ G) (I : Joint.Mark R) :
    Schatten.norm 4 (Ladder.Low.keep (fun x _ => Lift.test (I.label s w) x) (three i j ν R s w)) +
    Schatten.norm 4 (Ladder.Low.keep (fun _ p => Lift.test (I.label s w) p.1) (three i j ν R s w)) ≤
      2 * C * G * w^(1/1000:ℝ) * I.size^(9/20:ℝ) := by
  refine (add_le_add
    (h.cubic hs hw hw' hG 0 I (fun x _ => Lift.test (I.label s w) x) fun _ _ h => h)
    (h.cubic hs hw hw' hG 1 I (fun _ p => Lift.test (I.label s w) p.1) fun _ _ h => h)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero
end
