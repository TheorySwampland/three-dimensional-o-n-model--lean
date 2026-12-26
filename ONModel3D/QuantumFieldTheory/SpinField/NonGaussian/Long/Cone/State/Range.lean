module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Row

/-! Choose the allowed damage and the first scale once for all depths up to a given one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter
open Bridge Threshold
open Long.Profile (Selected)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c A η ξ ρ : ℝ} {M : ℕ} {r : Demand}

/-- For finitely many depths one allowed damage and one first scale suffice. -/
theorem SurvivalOn.range {P : ℕ → Prop} (h : SurvivalOn ν η ρ ξ M r V c A P)
    (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ v in atTop, P v → ∀ m ≤ k, 3 ≤ m →
      Good ν ρ ε M r v m V c (A * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m)) := by
  have hh (m : ℕ) : ∃ n : ℕ, 3 ≤ m → ∀ᶠ v in atTop, P v →
      Good ν ρ (1/((n:ℝ)+1)) M r v m V c (A * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m)) := by
    by_cases hm : 3 ≤ m
    · obtain ⟨n,hn⟩ := h m hm
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun h => (hm h).elim⟩
  choose n hn using hh
  let l := (Finset.range (k+1)).sup n
  refine ⟨1/((l:ℝ)+1),by positivity,?_⟩
  have he : ∀ᶠ v in atTop, ∀ m ∈ Finset.range (k+1), 3 ≤ m → P v →
      Good ν ρ (1/((n m:ℝ)+1)) M r v m V c (A * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m)) := by
    refine (Filter.eventually_all_finset _).mpr fun m _ => ?_
    by_cases hm : 3 ≤ m
    · exact (hn m hm).mono fun v hv _ => hv
    exact .of_forall fun v h => (hm h).elim
  filter_upwards [he] with v hv hs m hm hm' S hS hw hl e hu
  have hr : m ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
  refine hv m hr hm' hs S hS hw (hS.small_mono hν hl ?_) e hu
  have hc : (n m:ℝ) ≤ l := by exact_mod_cast Finset.le_sup (f := n) hr
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem Survival.range (h : Survival ν η ρ ξ M r V c A) (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ v in atTop, Selected ν η v → ∀ m ≤ k, 3 ≤ m →
      Good ν ρ ε M r v m V c (A * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m)) :=
  SurvivalOn.range (P := Selected ν η) h hν k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
