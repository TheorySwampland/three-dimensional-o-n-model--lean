module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Vanishing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Sampling

/-! Pass the real shift recurrence and any uniform post-cubic remainder bound directly to the ordinary exterior formulation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open Flow.Slot (scale Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local.Point (pointMap pointMap_apply)
open Recovery.Local.Grid (selected point)
open Mark.Book (Remote)

variable {η : Wide} {γ : ℝ} {j : ℕ} {r : Room F q η γ}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    {V I : Values n (Mass F q)}
    {A : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q)}
    {h₀ : 0 ≤ q} {h : Window F q u k S a}


open Localized (kill)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (o : F.Tables) {x : (ι → ℝ) → Table.Map F.Tone}

theorem decay (hx : AnalyticAt ℝ x 0) {ρ C : ℝ} (hρ : 0 < ρ)
    (hb : ρ < (F.ratio.val^3)⁻¹) (hA : ∀ d, ‖A d‖ ≤ C * ρ^d)
    {l : List ℝ} (hl : ∀ c ∈ l, (F.ratio.val^3)⁻¹ ≤ c)
    (hr : ∀ (X : Values n (Mass F q)) (O : Family), Remote F O →
      ∀ L : Module.Dual ℝ (Jet ℂ n), kill l (fun d => L (Local.read
        ((fun i => Initial.Window.shrink r d (X i)) - A d X)
        (Local.exteriorTest hn ψ r.fit.one r.upper η o x O))) = 0) :
    SpectrumBound r (exteriorRead hn ψ r.fit.one r.upper η o x) A l C ρ⁻¹ := by
  refine ⟨?_,fun d => by rw [inv_inv]; exact hA d,hl,fun X O ho L => ?_⟩
  · rw [← inv_inv (F.ratio.val^3)]
    exact inv_lt_inv₀ (inv_pos.mpr (pow_pos F.ratio.property 3)) hρ |>.mpr hb
  simpa only [Local.read_exterior hn ψ r.fit.one r.upper η o hx] using!
    hr X O ho L

theorem scale_grid (p d t : ℕ) (hh : F.ratio.val^p = b) (ha : a.val = (b^t)⁻¹) :
    a.val * (scale F (p*d)).val = (b^(d+t))⁻¹ := by
  rw [ha,Flow.Slot.scale_val,pow_mul,hh,pow_add,mul_inv_rev]

theorem beyond (p : ℕ) (hh : F.ratio.val^p = b) (hb : 1 < b)
    {β : ℝ} (hβ : F.ratio.val^3 < β) : b^3 < β^p := by
  have hp : p ≠ 0 := by
    intro he
    rw [he,pow_zero] at hh
    exact hb.ne hh
  rw [← hh,← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_lt_pow_left₀ hβ (pow_pos F.ratio.property 3).le hp

theorem eventually_fits (F : Network.Flow.Frame κ) (p : ℕ) (hh : F.ratio.val^p = b)
    (hb : 1 < b) (hq : 0 < q) (D : Finset Site) :
    ∀ᶠ d : ℕ in Filter.atTop, (scale F (p*d)).val * (Cylinder.extent D + q) ≤ q ∧
      (scale F (p*d)).val * (1+q) ≤ q := by
  have ht : Filter.Tendsto (fun d : ℕ => (scale F (p*d)).val) Filter.atTop (𝓝 0) := by
    simp only [Flow.Slot.scale_val,pow_mul,hh,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_pos.mpr (zero_lt_one.trans hb)).le (inv_lt_one_of_one_lt₀ hb)
  exact ((ht.mul_const _).eventually (ge_mem_nhds (by rwa [zero_mul]))).and
    ((ht.mul_const _).eventually (ge_mem_nhds (by rwa [zero_mul])))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
