module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Pair
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # A directed family of local symmetry trials -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open Filter
open scoped Topology InnerProductSpace
open Lower.Contact (openSquare)

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}

/-- Finite trial selection gives a net whose states converge on bounded
local tests and whose transported readings have local models in both directions. -/
theorem trials (h : Ambient Ω M) (m : Magnetic Ω M j D) (f : Frames Ω M j D)
    (x : H) (hx : x ∉ Set.range j) :
    ∃ (A : H →L[ℂ] H) (δ : ℝ), Local M A ∧ 0 < δ ∧ 4*‖x-A Ω‖^2 < δ ∧
      ∃ (ι : Type) (t : ι → Trial Ω M D A δ) (V : Ultrafilter ι),
        Tendsto (fun i => (t i).r) V atTop ∧
        Condition Ω M V (fun i => (t i).ξ) ∧
        Models V (fun i => (t i).ξ) (fun i => (t i).u) M ∧
        Models V (fun i => (t i).ξ) (fun i => (t i).u⁻¹) M := by
  classical
  obtain ⟨A,δ,hA,hδ,hd,htrial⟩ := trial h m f x hx
  let ι := Finset (Test M) × ℕ
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  choose t hrad hlo htest using (fun i : ι => htrial i.1 i.2 (ε i.2) (hε i.2))
  let V : Ultrafilter ι := Ultrafilter.of atTop
  have hV : (V : Filter ι) ≤ atTop := Ultrafilter.of_le _
  have hn : Tendsto (fun i : ι => i.2) V atTop := by
    apply tendsto_atTop.mpr
    intro n
    have htail : ∀ᶠ i : ι in atTop, n ≤ i.2 := by
      refine eventually_atTop.mpr ⟨(∅,n), fun i hi => ?_⟩
      change (∅ : Finset (Test M)) ⊆ i.1 ∧ n ≤ i.2 at hi
      exact hi.2
    exact htail.filter_mono hV
  have hr : Tendsto (fun i : ι => (i.2 : ℝ)) V atTop := tendsto_natCast_atTop_atTop.comp hn
  have he : Tendsto (fun i : ι => ε i.2) V (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  refine ⟨A,δ,hA,hδ,hd,ι,t,V,tendsto_atTop_mono hrad hr,?_,?_⟩
  · refine ⟨fun i => (t i).unit,?_⟩
    intro X hX
    obtain ⟨C,_,hb,hX,K,hK⟩ := hX
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Tendsto (fun i : ι => ε i.2 * K) V (𝓝 0) := by
      simpa only [zero_mul] using he.mul_const K
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hr.eventually (eventually_square hb)] with i hi
    exact (hlo i (X i) (h.generated.mono hi (hX i))).trans
      (mul_le_mul_of_nonneg_left (hK i) (hε i.2).le)
  · let U (b : Bool) (i : ι) := if b then (t i).u⁻¹ else (t i).u
    have hm (b : Bool) : Models V (fun i => (t i).ξ) (U b) M := by
      intro s
      have hcoeff (i : ι) : ∃ X ∈ M s.window, ‖X‖ ≤ ‖s.op‖+1 ∧
          (s ∈ i.1 → ‖U b i (s.op (t i).ξ)-X (t i).ξ‖ ≤ ε i.2) := by
        by_cases hs : s ∈ i.1
        · obtain ⟨hfwd,hback⟩ := htest i s hs
          cases b
          · obtain ⟨X,hX,hK,hXε⟩ := hfwd
            exact ⟨X,hX,hK,fun _ => hXε⟩
          · obtain ⟨X,hX,hK,hXε⟩ := hback
            exact ⟨X,hX,hK,fun _ => hXε⟩
        · have h0 : ‖(0 : H →L[ℂ] H)‖ ≤ ‖s.op‖+1 := by
            rw [norm_zero]
            positivity
          exact ⟨0,zero_mem _,h0,fun hh => (hs hh).elim⟩
      choose X hX hK hXε using hcoeff
      refine ⟨X,hX,⟨‖s.op‖+1,hK⟩,?_⟩
      have htail : ∀ᶠ i : ι in atTop, s ∈ i.1 := by
        refine eventually_atTop.mpr ⟨({s},0), fun i hi => ?_⟩
        change ({s} : Finset (Test M)) ⊆ i.1 ∧ 0 ≤ i.2 at hi
        exact hi.1 (Finset.mem_singleton_self s)
      have hmem : ∀ᶠ i in (V : Filter ι), s ∈ i.1 := htail.filter_mono hV
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
      exact hmem.mono fun i hi => hXε i hi
    exact ⟨hm false,hm true⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
