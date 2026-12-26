module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Interpolate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Quad
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Band

/-! The fourth sum of the second cumulant restricted to the observation faces.
The mark is fixed before summing over the dyadic diameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero

open Finset MeasureTheory Ladder

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R k l : ℕ} {ρ C G s w : ℝ}

private def singleColumn {V : Type} (x : V) (_ : {l : Fin 2 // l ≠ 0}) : V := x

private theorem single_injective {V : Type} : Function.Injective (singleColumn (V := V)) :=
  fun _ _ h => congrFun h ⟨1,by decide⟩

private theorem from_single {V : Type} (x y : V) : Cumulant.Count.glue (0 : Fin 2) x
    (singleColumn y) = ![x,y] := by
  funext l
  fin_cases l <;> rfl

private theorem quad_piece (h : Estimate i j ν R ρ C) (hs : s ≤ 1) (hw : 1/R ≤ w)
    (hw' : w ≤ 1) (hk : 2^k ≤ R+1) (hl : l ≤ Nat.log 2 R) :
    Ladder.Low.quad (fun c : Fin (2^k) => Schatten.norm 4
      (Ladder.Low.keep (fun x _ => Cut.faceCell Cut.slabHeight k x = c)
        (part i j ν R (0 : Fin 2) (singleColumn (V := SiteIn s w R)) l))) ≤
      C * w^(1/1000:ℝ) * (1/(2:ℝ)^k)^(1/32:ℝ) * ((2:ℝ)^l)^(-(1/20):ℝ) := by
  let g := singleColumn (V := SiteIn s w R)
  let M := part i j ν R (0 : Fin 2) g l
  let f : SiteIn s w R → Fin (2^k) := Cut.faceCell Cut.slabHeight k
  let B := C * ((2:ℝ)^l)^power ρ 2
  have hC := zero_lt_one.trans_le h.constant
  have hR : (0:ℝ) < R := by exact_mod_cast h.radius
  have hw₀ := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/R) hw
  have hg : Function.Injective g := single_injective
  refine quadratic_le (Ladder.Low.quad_nonneg _) hC hw₀ hw' (by positivity)
    (one_le_pow₀ one_le_two) h.rate ?_ ?_
  · exact (quad_le_four f M).trans (h.fourth hs hw hw' le_rfl (by decide) hl
      (a := 0) hg M fun _ _ => le_rfl)
  have hM : Schatten.norm 2 M ≤ B := by
    have h₁ : Ladder.Low.keep (fun _ _ => True) M = M := by
      ext x y
      simp [Ladder.Low.keep]
    have h₂ := h.square le_rfl (by decide : 2 ≤ 3) hl (a := 0) hg 0 none
      (fun _ _ => True) fun _ _ _ => trivial
    change Schatten.norm 2 (Ladder.Low.keep (fun _ _ => True) M) ≤
      C * (1:ℝ)^(1/2:ℝ) * ((2:ℝ)^l)^power ρ 2 at h₂
    rwa [h₁,Real.one_rpow,mul_one] at h₂
  rw [mul_right_comm C ((1/(2:ℝ)^k)^(1/4:ℝ))]
  refine quad_le_square f M (by positivity) (by positivity) hM fun c => ?_
  let I : Joint.Mark R := some (Joint.Tag.atLevel hk c.isLt)
  have he : I.size = 1/(2:ℝ)^k := Joint.Tag.width_div (Joint.Tag.atLevel hk c.isLt)
  have h₁ := h.square le_rfl (by decide : 2 ≤ 3) hl (a := 0) hg 0 I
    (fun x _ => f x = c) fun x y hx => by rw [Cumulant.Count.glue_self]; exact hx
  rw [he,mul_right_comm C] at h₁
  exact h₁

/-- The static dyadic fourth sum of all restricted rows of the second cumulant. -/
theorem Estimate.two_le (h : Estimate i j ν R ρ C) (hs : s ≤ 1) (hw : 1/R ≤ w) (hw' : w ≤ 1)
    (hG : ∑ l ∈ range (Nat.log 2 R + 1), ((2:ℝ)^l)^(-(1/20):ℝ) ≤ G) (hk : 2^k ≤ R+1) :
    Ladder.Low.quad (fun c : Fin (2^k) => Schatten.norm 4
      (Ladder.Low.keep (fun x _ => Cut.faceCell Cut.slabHeight k x = c) (two i j ν R s w))) ≤
        C * G * w^(1/1000:ℝ) * ((2:ℝ)^k)^(-(1/32):ℝ) := by
  let M := part i j ν R (0 : Fin 2) (singleColumn (V := SiteIn s w R))
  have he : two i j ν R s w = ∑ l ∈ range (Nat.log 2 R + 1), M l := by
    unfold M
    rw [sum_part]
    simp only [two,from_single]
  have hp : ((2:ℝ)^k)^(-(1/32):ℝ) = (1/(2:ℝ)^k)^(1/32:ℝ) := by
    rw [one_div ((2:ℝ)^k),Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]
  rw [he,Ladder.Low.quad_direct,Ladder.Low.direct_sum,hp]
  refine (Schatten.norm_sum_le (by norm_num) _ _).trans
    (sum_diameter hG (zero_le_one.trans h.constant)
      (le_trans (by positivity : (0:ℝ) ≤ 1/R) hw) (by positivity) fun l hl => ?_)
  rw [← Ladder.Low.quad_direct]
  exact quad_piece h hs hw hw' hk hl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero
end
