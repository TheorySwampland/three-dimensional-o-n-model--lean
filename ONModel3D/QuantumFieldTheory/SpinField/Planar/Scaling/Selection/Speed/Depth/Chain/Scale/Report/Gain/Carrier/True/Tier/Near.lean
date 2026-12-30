module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Duo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Known
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exchange of the letter of the first cell feels only the letters
near this cell. The error is bounded by a function of the joint report
with an exponentially small mean, for all outer spins at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Probe
open Block (tile region)
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band (domain)
open Spin (joint)
open UniqueCFT.Report (Law)
open Stress.Fixed.Gap.Report (Test)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

theorem records_draw {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {L : ℕ}
    (P : Sensor A 0 L) (ν : ProbabilityMeasure Ω) (n : ℕ) :
    P.Records ν (words ((reader P).draw ν) n) := fun y => by
  rw [words_atom,Reference.Sensor.draw_entries]
  rfl

theorem move_zero (S : Finset Site) : move 0 S = S := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
    have hx : x = 0 + i := he.symm
    rwa [hx,zero_add]
  · intro h
    exact Finset.mem_map.mpr ⟨_,h,zero_add x⟩

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C] {L N : ℕ}
    {P : Sensor F 0 L} {K : F → Law C} {S : Set Site} {κ : ℝ}

/-- The quotient of the two letter probabilities of one cell. -/
def quot (P : Sensor F 0 L) (Q : Sensor C 0 L) (κ : ℝ) (a : F × C) (σ : Ω) : ℝ :=
  κ*((P.read σ 0).mass a.1/(Q.read σ 0).mass a.2)

omit [Nonempty F] [Nonempty C] in
theorem quot_bounds {Q : Sensor C 0 L} (hκ : 0 < κ) (hP : Floor P κ) (hQ : Floor Q κ) (a : F × C) (σ : Ω) :
    κ^2 ≤ quot P Q κ a σ ∧ quot P Q κ a σ ≤ 1 := by
  have h₁ := hP σ 0 a.1
  have h₂ := hQ σ 0 a.2
  have h₃ := (P.read σ 0).le_one a.1
  have h₄ := (Q.read σ 0).le_one a.2
  have h₅ : 0 < (Q.read σ 0).mass a.2 := hκ.trans_le h₂
  rw [quot,← mul_div_assoc]
  constructor
  · rw [le_div_iff₀ h₅]
    nlinarith
  · rw [div_le_one h₅]
    nlinarith

omit [Nonempty F] [Nonempty C] in
theorem quot_test {Q : Sensor C 0 L} (hκ : 0 < κ) (hP : Floor P κ) (hQ : Floor Q κ) (a : F × C) :
    Test (quot P Q κ a) 1 := by
  refine ⟨((P.measurable 0 a.1).div (Q.measurable 0 a.2)).const_mul κ,fun σ => ?_⟩
  have h := quot_bounds hκ hP hQ a σ
  rw [abs_of_nonneg ((sq_nonneg κ).trans h.1)]
  exact h.2

omit [Nonempty F] [Nonempty C] in
theorem quot_depends (Q : Sensor C 0 L) (a : F × C) :
    DependsOn (quot P Q κ a) (tile 0 L 0 : Set Site) := fun σ τ h => by
  have h₁ : (P.read σ 0).mass a.1 = (P.read τ 0).mass a.1 := P.support 0 a.1 h
  have h₂ : (Q.read σ 0).mass a.2 = (Q.read τ 0).mass a.2 := Q.support 0 a.2 h
  rw [quot,quot,h₁,h₂]

/-- The exchange is the logarithm of a mean of the quotient. -/
theorem swap_mean {Q : Sensor C 0 L} (hκ : 0 < κ) {T : Finset Site} (hT : T ⊆ box N)
    (h₀ : (0:Site) ∈ T) (z : Site → F × C) (σ : Ω) :
    swapAt P Q T 0 z σ = Real.log (κ*(Fintype.card C:ℝ)/Fintype.card F) -
      Real.log (∫ τ, quot P Q κ (z 0) τ ∂(resample (mix P Q (earlier 0)) ((box N).restrict z) T σ).toMeasure) := by
  have hc : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hf : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hz : (0:Site) ∉ earlier 0 := fun h => lt_irrefl (toLex (0:Site)) h
  let M := mix P Q (earlier 0)
  let r := κ*(Fintype.card C:ℝ)/Fintype.card F
  have hr : 0 < r := by positivity
  have hm : Measurable (quot P Q κ (z 0)) :=
    ((P.measurable 0 (z 0).1).div (Q.measurable 0 (z 0).2)).const_mul κ
  have he : (fun τ => quot P Q κ (z 0) τ*chance M z T τ) =
      fun τ => r*chance (mix P Q (insert 0 (earlier 0))) z T τ := funext fun τ => by
    have hrest : ∏ i ∈ T.erase 0, (M.read τ i).mass (z i) =
        ∏ i ∈ T.erase 0, ((mix P Q (insert 0 (earlier 0))).read τ i).mass (z i) :=
      prod_congr rfl fun i hi => by
        have hi := (mem_erase.mp hi).1
        by_cases hs : i ∈ earlier 0
        · rw [mix_in hs,mix_in (Set.mem_insert_of_mem _ hs)]
        · rw [mix_out hs,mix_out (by simp [hs,hi])]
    have hq := (Q.read τ 0).positive (z 0).2
    rw [chance,chance,← mul_prod_erase T _ h₀,← mul_prod_erase T _ h₀,hrest,mix_out hz,
      mix_in (Set.mem_insert _ _),quot]
    simp only [r]
    field_simp
  have hp : 0 < total (region 0 L T) (chance (mix P Q (insert 0 (earlier 0))) z T) σ :=
    total_pos (chance_bounded ..) (chance_pos _ z T) _ _
  have hp' : 0 < total (region 0 L T) (chance M z T) σ :=
    total_pos (chance_bounded ..) (chance_pos _ z T) _ _
  have ht : total (region 0 L T) (fun τ => r*chance (mix P Q (insert 0 (earlier 0))) z T τ) σ =
      r*total (region 0 L T) (chance (mix P Q (insert 0 (earlier 0))) z T) σ :=
    total_pull (fun _ _ _ => rfl) _ _
  rw [resample_chance M z hT hm σ,he,ht,Real.log_div (by positivity) hp'.ne',
    Real.log_mul hr.ne' hp.ne',swapAt,load,load]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
