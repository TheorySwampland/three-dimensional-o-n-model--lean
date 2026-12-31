module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Translate
import Mathlib.Tactic.Positivity

/-! The price for one side of a microscopic corner is uniform over
the intermediate rectangles and over all clipped face choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Real (exp)
open Finset Function
open Angle (TruncatesAt)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Reflect.Trial (rungAt rungAt_eq)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N n t k m R : ℕ} {P : Sensor A 0 L}
    {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {C H d κ δ X : ℝ} {v b : Site} {j : Fin 3}

def Faces (P : Sensor A 0 L) (μ : Measure (Word A N × Ω)) (k n R : ℕ) (X : ℝ) :=
  ∀ {a b : Site} {j : Fin 3}, b j - a j = R → (∀ i, b i - a i ≤ R) → cells a b ⊆ box n →
    lpNorm (face P a b j) k μ ≤ X

theorem faces (hν : IsFreeBoundaryState betaChi ν) (hk : 1 ≤ k)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (C : ℝ) (hH : 0 ≤ H) (hd : 0 < d) :
    ∃ M > (0:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {L N n t R : ℕ} {P : Sensor A 0 L} {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ],
      Carrier.Floor P κ → Density ν μ L (n+1) (exp (volume R*C)) →
      TruncatesAt P μ t n (H*exp (-(d*R))) → 2 ≤ R → t < R → n ≤ N →
      Faces P μ k n R (M * exp (-(d/4/k*R))) := by
  obtain ⟨M,hM,hm⟩ := face_decay hν hk hκ hκ' C hH hd
  refine ⟨max 1 M,by positivity,?_⟩
  intro A _ _ _ _ L N n t R P μ _ hP hw ht hr hlen hn a b j hR hb ha
  have hN := ha.trans (Critical.Cut.box_subset hn)
  have hi := (hm hP hw ht hR hr hlen hb hN ha).2
  refine (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (show k ≠ 0 by omega)).mp ?_
  rw [lpNorm_power (face_measurable hR hr hN).aestronglyMeasurable hk,mul_pow,
    ← Real.exp_natCast_mul]
  have he : (k:ℝ) * (-(d/4/k*R)) = -(d/4*R) := by
    rw [mul_neg,← mul_assoc,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  rw [he]
  exact hi.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))) (Real.exp_pos _).le)

def boxCut (P : Sensor A 0 L) (v b : Site) (q : Word A N × Ω) :=
  cut P (Carrier.extend q.1) v b q.2

theorem edge (h : Reported ν p P κ δ) (hk : 1 ≤ k) (hf : Faces P μ k n R X)
    (hX : 0 ≤ X) (hj : b j - v j = R) (hb : ∀ i, b i - v i ≤ R)
    (hv : cells v b ⊆ box n) :
    lpNorm (boxCut P v b - boxCut P v (update b j (b j-1))) k μ ≤ 8*X := by
  let I := univ.filter fun g : Fin 3 → Bool => g j = false
  let F (g : Fin 3 → Bool) (q : Word A N × Ω) := sign g * face P (v + step g) b j q
  have hS (g : Fin 3 → Bool) : cells (v + step g) b ⊆ box n := by
    refine fun x hx => hv (mem_cells.mpr fun i => ?_)
    have := mem_cells.mp hx i
    simp only [Pi.add_apply,step] at this
    split_ifs at this <;> omega
  have hm (g : Fin 3 → Bool) (_ : g ∈ I) : MemLp (F g) k μ := by
    have hl := (Carrier.local_mixed h.positive h.floor h.one (K := slab (v + step g) b j ((v + step g) j))
      (J := slab (v + step g) b j (b j)) (hS g)).const_mul (sign g)
    obtain ⟨B,hB⟩ := hl.bounded
    have he : Measurable (F g) := measurable_from_prod_countable_right fun x =>
      hl.measurable (Carrier.extend x)
    exact MemLp.of_bound he.aestronglyMeasurable B (.of_forall fun q => by
      rw [Real.norm_eq_abs]; exact hB _ _)
  have he : boxCut P v b - boxCut P v (update b j (b j-1)) = ∑ g ∈ I, F g := by
    funext q
    rw [Pi.sub_apply,Finset.sum_apply,boxCut,boxCut,cut_step]
    refine sum_congr rfl fun g hg => ?_
    have hg₀ := (mem_filter.mp hg).2
    simp [F,face,step,hg₀]
  rw [he]
  refine (lpNorm_sum_le hm (by exact_mod_cast hk)).trans ?_
  have hb' (g : Fin 3 → Bool) (hg : g ∈ I) : lpNorm (F g) k μ ≤ X := by
    have hg' := (mem_filter.mp hg).2
    have ht := lpNorm_const_smul (sign g) (face (N := N) P (v + step g) b j) μ (p := k)
    rw [coe_nnNorm,Real.norm_eq_abs,abs_sign,one_mul] at ht
    refine ht.trans_le (hf (by simp [step,hg',hj]) (fun i => ?_) (hS g))
    have := hb i
    simp only [Pi.add_apply,step]
    split <;> omega
  refine (sum_le_sum hb').trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (card_filter_le univ (fun g : Fin 3 → Bool => g j = false)).trans (by simp : (univ : Finset (Fin 3 → Bool)).card ≤ 8)) hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
