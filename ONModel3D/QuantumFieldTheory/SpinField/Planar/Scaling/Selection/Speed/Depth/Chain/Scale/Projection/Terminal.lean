module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Advance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall

/-! The other letters in an observed word form a bounded factor
outside each differentiated child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Letter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (tile tile_disjoint width)
open Thermal.Exclusion.Wall.Prediction (Pin)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] {l N : ℕ}

def tail (P : Sensor A 0 l) (v : Word A N) (i : ↥(box N)) (σ : Ω) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (P.read σ j.val).mass (v j)

theorem tail_continuous {P : Sensor A 0 l}
    (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    (v : Word A N) (i : ↥(box N)) : Continuous (tail P v i) :=
  continuous_finsetProd _ fun j _ => hp j.val (v j)

theorem tail_outside (P : Sensor A 0 l) (v : Word A N) (i : ↥(box N)) :
    DependsOn (tail P v i) (tile 0 l i.val : Set Site)ᶜ := by
  intro σ τ hστ
  unfold tail
  refine Finset.prod_congr rfl fun j hj => P.support j.val (v j) ?_
  have hji : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
  intro x hx
  exact hστ x (fun hi => Finset.disjoint_left.mp (tile_disjoint 0 l hji) hx hi)

theorem tail_bound (P : Sensor A 0 l) (v : Word A N) (i : ↥(box N)) (σ : Ω) :
    |tail P v i σ| ≤ 1 := by
  unfold tail
  rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (Law.positive _ (v j)).le)]
  exact Finset.prod_le_one₀ (fun j _ => (Law.positive _ (v j)).le)
    (fun j _ => (P.read σ j.val).le_one (v j))

private theorem pin_mean {ν : ProbabilityMeasure Ω} {H : ℝ} {V : Ω → A → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hp : Pin H)
    (hV : ∀ a, Continuous (fun σ => V σ a))
    (hs : ∀ a, DependsOn (fun σ => V σ a) (box l : Set Site)) (u : Site) :
    (∫ σ, ∑ a, |V (StatisticalMechanics.shift u σ) a| ∂ν.toMeasure) ≤ H * Gain.size l V := by
  let F : Observable := fun σ => ∑ a, |V σ a|
  let r := reference l
  have hr : 0 < r := by unfold r reference width; omega
  have hl : l ≤ r := by unfold r reference width; omega
  have hc : Continuous F := continuous_finsetSum _ fun a _ => (hV a).abs
  have hF : IsBoundedObservable F := IsBoundedObservable.of_continuous hc
  have hloc : DependsOn F (box r : Set Site) := by
    intro σ τ hστ
    exact Finset.sum_congr rfl fun a _ => congrArg abs (hs a fun x hx =>
      hστ x (Cut.box_subset hl hx))
  have hx : Apart (fun _ : Fin 1 => 0) r := fun i j h => (h (Subsingleton.elim i j)).elim
  have hb := (WallGate.wall_bound hν hH hr (hp r hr) hx).estimate hν hr hx
    (X := fun _ => F) (fun _ => hF) (fun _ => hloc)
  have hz (σ : Ω) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext x
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  have hb' : (∫ σ, F σ ∂ν.toMeasure) ≤ H * prediction F r := by
    simpa only [boxWord,Fin.prod_univ_one,hz,pow_one] using (le_abs_self _).trans hb
  have ha (σ : Ω) : |F σ| = F σ := abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hpred : prediction F r ≤ Gain.size l V := by
    simpa only [ha,r,F,Gain.size] using prediction_le_integral hr hF.1 (hF.integrable (freeCube r))
  have he := integral_translate u ν hc
  rw [(translationInvariant_iff ν).mp (NonGaussian.Threshold.reflected hν).1.stationary u] at he
  exact he.symm.le.trans (hb'.trans (mul_le_mul_of_nonneg_left hpred hH.le))

theorem terminal_bound {ν : ProbabilityMeasure Ω} {H : ℝ} {V : Ω → A → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hp : Pin H)
    (hV : ∀ a, Continuous (fun σ => V σ a))
    (hs : ∀ a, DependsOn (fun σ => V σ a) (box l : Set Site)) (P : Sensor A 0 l)
    (hP : ∀ i a, Continuous (fun σ => (P.read σ i).mass a)) (v : Word A N) :
    |∫ σ, ∑ i, tail P v i σ * V (StatisticalMechanics.shift (Block.center 0 l i.val) σ) (v i)
      ∂ν.toMeasure| ≤ (box N).card * H * Gain.size l V := by
  let Y (i : ↥(box N)) (σ : Ω) := V (StatisticalMechanics.shift (Block.center 0 l i.val) σ)
  have hY (i : ↥(box N)) (a : A) : Continuous (fun σ => Y i σ a) :=
    (hV a).comp (continuous_shift _)
  have hi (i : ↥(box N)) :
      Integrable (fun σ => tail P v i σ * Y i σ (v i)) ν.toMeasure :=
    ((tail_continuous hP v i).mul (hY i (v i))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_finsetSum _ fun i _ => hi i]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ↥(box N), H * Gain.size l V := Finset.sum_le_sum fun i _ => by
      refine (abs_integral_le_integral_abs.trans ?_).trans
        (pin_mean hν hH hp hV hs (Block.center 0 l i.val))
      have hsum : Continuous (fun σ => ∑ a, |Y i σ a|) :=
        continuous_finsetSum _ fun a _ => (hY i a).abs
      apply integral_mono (hi i).abs (hsum.integrable_of_hasCompactSupport (.of_compactSpace _))
      intro σ
      change |tail P v i σ * Y i σ (v i)| ≤ ∑ a, |Y i σ a|
      rw [abs_mul]
      exact ((mul_le_mul_of_nonneg_right (tail_bound P v i σ) (abs_nonneg _)).trans_eq
        (one_mul _)).trans (Finset.single_le_sum (fun a _ => abs_nonneg (Y i σ a))
          (Finset.mem_univ (v i)))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
