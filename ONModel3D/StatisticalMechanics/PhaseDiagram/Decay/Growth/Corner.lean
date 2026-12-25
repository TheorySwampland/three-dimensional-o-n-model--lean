module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Comparable
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Reflect
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Quad
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Cube

/-! The four cubes of twoplane/regular.md at a record of the second charge. The two
double labels are at distance `R`, each ordinary label is much closer to one of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The smoothed amplitude at a fixed fraction of a record. -/
theorem envelope_record (hρ : 0 ≤ ρ) {C₀ Λ : ℝ} {R d : ℕ} (hd : 1 ≤ d) (hR : d ≤ R)
    (hΛ : (R:ℝ) ≤ Λ * d) (h : IsRecord (double i j ν) ρ C₀ R) :
    envelope i j ν ρ d ≤ Λ ^ ρ * (C₀ * double i j ν R) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine (envelope_scale hd hR).trans (mul_le_mul ?_ ((record_iff (hd.trans hR)).mp h) ?_ ?_)
  · exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hd').mpr hΛ) hρ
  · refine le_trans ?_ (double_le_envelope (hd.trans hR))
    exact Real.sqrt_nonneg _
  · exact Real.rpow_nonneg (by have : (0:ℝ) ≤ R := R.cast_nonneg
                               by_contra hn; push Not at hn; nlinarith) _

/-- Two opposite double labels and two opposite ordinary labels, all far apart. -/
theorem six_bound (e : Exchange i j ν) (q : Reflected i j ν) (p : Profile i j ν) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y u v : Site) (d : ℕ), 1 ≤ d → d ≤ radius (x - y) →
      d ≤ radius (u - x) → d ≤ radius (u - y) → d ≤ radius (v - x) → d ≤ radius (v - y) →
      d ≤ radius (u - v) → table i j ν {u,x,x} {v,y,y} ≤
        C * (envelope i j ν ρ d ^ 2 * axial i j ν (d / 4)) := by
  obtain ⟨C,hC,h⟩ := separated e q p hρ 4
  refine ⟨C,hC,fun x y u v d hd hxy hux huy hvx hvy huv => ?_⟩
  have hh := h (I := Bool) (O := Bool) (fun a => cond a y x) (fun a => cond a v u) (fun _ => d)
    (fun _ => d) (fun _ => hd) (by
      rintro (_ | _) (_ | _) hab
      · exact (hab rfl).elim
      · exact le_max_of_le_right hxy
      · exact le_max_of_le_right (by rw [radius_comm]; exact hxy)
      · exact (hab rfl).elim) (by
      rintro (_ | _) (_ | _)
      exacts [le_max_of_le_right hux,le_max_of_le_right hvx,le_max_of_le_right huy,
        le_max_of_le_right hvy]) (by
      rintro (_ | _) (_ | _)
      exacts [le_max_of_le_right hux,le_max_of_le_right huy,le_max_of_le_right hvx,
        le_max_of_le_right hvy]) (by
      rintro (_ | _) (_ | _) hab
      · exact (hab rfl).elim
      · exact le_max_of_le_right huv
      · exact le_max_of_le_right (by rw [radius_comm]; exact huv)
      · exact (hab rfl).elim) {false} {true} {false} {true} (by simp) (by simp) (by simp)
  have he (a b : Site) : ({a} + {a} + {b} : Multiset Site) = {b,a,a} := by
    rw [add_comm]; rfl
  simp only [doubled,Finset.singleton_val,Multiset.map_singleton,Bool.cond_true,Bool.cond_false,he] at hh
  refine hh.trans_eq ?_
  rw [Finset.prod_union (by simp),Finset.prod_union (by simp)]
  simp only [Finset.prod_singleton]
  rw [mul_assoc C,Real.mul_self_sqrt (p.pos _).le,sq,mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
