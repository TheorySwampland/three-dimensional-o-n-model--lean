module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Offset

/-! The grouped cumulant estimate at records. The inputs for the tower and all its numerical
costs are shared with the ordinary record estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (Family Reach initial cost cum)
open Cumulant.Model (Param choice)

variable {β ε ρ : ℝ} {a b : Fin N}

/-- At the auxiliary positions `y`, only the ordinary merge cost has to be bounded. -/
theorem grouped_record (h : Setting β ν a b) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hρ : 0 ≤ ρ) (hρ' : 2*ρ ≤ 5/2) (C₀ : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double a b ν) ρ C₀ R →
      ∀ (W : ℝ) (J d : ℕ), W ≤ R → Levels ((n:ℝ)^20) W J → 1 ≤ d → d ≤ n →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x y : ι → Site) (L : ι → List (Finset ι)),
          Region ((n:ℝ)^20) W x L → Offset W x y L →
            ∀ D : Finset (Finset (Option ι)), Family D → (∀ C ∈ D, none ∉ C) →
              (∀ i, ∃ C ∈ D, some i ∈ C) → ∑ C ∈ D, #C ≤ d →
                ∀ Z₀ : ℝ, (∀ t s, Reach ⟨y, fun _ _ => True, fun l => ((n^20:ℕ):ℝ)^l, fun l =>
                  Cumulant.Model.Apart y ∅ (((n^20:ℕ):ℝ)^10 * ((n^20:ℕ):ℝ)^l *
                    max 1 (W / ((n^20:ℕ):ℝ)^l)^ε)⟩ 0 J (initial D) t s →
                  cost ((n^20:ℕ):ℝ) W ρ ε J t s ≤ Z₀) →
                |∏ C ∈ D, cum ν.toMeasure (fun j => j.elim (fun _ => 0) fun j => amp a b (x j)) C| ≤
                  (n:ℝ)^(48*d) * (double a b ν R * (R / W)^ρ)^Fintype.card ι *
                    (W / ((n:ℝ)^20)^J)^(ρ * Fintype.card ι) * Z₀ := by
  obtain ⟨c,C,u,n₀,hc,hr⟩ := Cumulant.Model.record_input h he (by linarith) hρ hρ' C₀ 1125
  refine ⟨n₀,fun n hn R hR hrec W J d hw hj hd hdn ι _ _ x y L hx hy D hD hnone hcov hl Z₀ hW => ?_⟩
  obtain ⟨hg,hR'⟩ := hr n hn
  obtain ⟨hP,hS,I,h₀,hJ⟩ := hR' R hR hrec W J d hw hj.low hd hdn
  let P := choice ε c u n d J W (double a b ν R * (R / W)^ρ) ρ
  have eq : (P.M:ℝ) = (n:ℝ)^20 := by change ((n ^ 20:ℕ):ℝ) = _; push_cast; rfl
  have hs : Levels P.M P.L P.J := by rw [eq]; exact hj
  have hx' : Region P.M P.L x L := by rw [eq]; exact hx
  have hg' := hx'.groups hP he' hs
  have ha := hx'.align hy hP he' hs
  have hrp := Current.signed h.state
  have hbound := plain hg' ha hrp.1 hrp.2.1 hP hS I h₀ hJ (mass_budget hc hP.K)
    hD hnone hcov hl hW
  have hz := (show 0 ≤ cost P.M P.L P.ρ P.ε P.J 0 (initial D) by
    have : 0 < P.L := hP.L
    unfold cost
    positivity).trans (hW 0 _ .start)
  exact hbound.trans (Cumulant.Model.record_price hg hP hdn hcov hl hz)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
