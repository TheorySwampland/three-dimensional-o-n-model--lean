module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism.Scalar

/-! Use the common exterior model on a periodic prism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (prismMap action side target uniform torusGain)
open Moderate (planar)
open Moderate.Coupling (Distinct)
open Outer (Table weak strong fourth)
open Five.Path (gap radial)

variable {N : ℕ+} {a b c d : Fin N} {β t q : ℝ}


def pair (hβ : 0 < β) (h : Distinct a b c d) (t : ℝ) (n M : ℕ) :
    Table N (Site n M) (Site n M × Fin 3) :=
  ⟨a,b,c,d,h,Prod.fst,Large.target (prismMap n M),fun _ => β,fun _ => hβ.le,
    fun e => t * uniform e⟩

variable (hβ : 0 < β) (h : Distinct a b c d) {n M : ℕ} [NeZero n] [NeZero M]

theorem net (hn : 2 ≤ n) (hM : 2 ≤ M) (t : ℝ) :
    let P := pair hβ h t n M
    Network P.u P.v P.J (6*β) :=
  Exchange.network hβ hn hM

omit [NeZero n] [NeZero M] in
theorem twist (ht : 0 ≤ t) (e : Site n M × Fin 3) : |(pair hβ h t n M).s e| ≤ t := by
  change |t * uniform e| ≤ t
  rw [abs_mul,abs_of_nonneg ht]
  exact mul_le_of_le_one_right ht (Moderate.Closure.abs_uniform_le e)

theorem gap_eq (t x : ℝ) :
    let P := pair hβ h t n M
    P.pressure (P.test gap x) =
      scalar β (fun τ => planar a b τ - planar c d τ) x n M := by
  dsimp only
  rw [Table.pressure_gap,scalar,Large.Plane.action_eq]
  rfl

theorem radial_eq (t x : ℝ) :
    let P := pair hβ h t n M
    P.pressure (P.test radial x) =
      scalar β (fun τ => Split.four (planar a b τ) (planar c d τ)) x n M := by
  dsimp only
  rw [Table.pressure_radial,scalar,Large.Plane.action_eq]
  rfl

theorem test (hN : 10 ≤ N.val) (hz : spontaneousMagnetization N β = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ᶠ j in atTop, ∀ᶠ m in atTop, (pair hβ h t (side m) (side j)).Test C t := by
  have hp := Pressure.bound hN hβ hz h.ab
  obtain ⟨C,hC,hd⟩ := on_prism hβ.le
    (Harmonic.difference_upper (by omega) hp h.ab h.cd)
  obtain ⟨C',hC',hr⟩ := on_prism hβ.le
    (Harmonic.radial_upper (by omega) hβ hp h.ab h.ac h.ad h.bc h.bd h.cd)
  refine ⟨C+C',by positivity,fun t ht ht₁ => ?_⟩
  have hh := Outer.weak_pos ht
  have hs := Outer.strong_pos ht
  have hf := Outer.fourth_pos ht
  filter_upwards [hd _ hh (Outer.weak_le ht ht₁),hd _ hs (Outer.strong_le ht ht₁),
    hr _ hf (Outer.fourth_le ht ht₁)] with j hw ha hb
  filter_upwards [hw,ha,hb] with m hw' ha' hb'
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [gap_eq]; exact hw'.trans (by gcongr; linarith)
  · rw [gap_eq]; exact ha'.trans (by gcongr; linarith)
  · rw [radial_eq]
    unfold Harmonic.power at hb'
    exact hb'.trans (by gcongr; linarith)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism
end
