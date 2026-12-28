module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Replaced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Relative
import Mathlib.Tactic.Linarith

/-! A single reserve pays for every relative shell substitution.
The old Gaussian data stay fixed during each comparison, including
while the newly revealed coordinates are restored. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

open Filter MeasureTheory Finset StatisticalMechanics Scale Grid UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open LayerBridge.Surface (InRegion)
open scoped Real

variable {ν : State} {α C U B κ F : ℝ} {J : ℕ}

theorem shell_of_withheld (h : Growth ν α C) (a : Reserve α J)
    (hh : 0 < step J) (hs : step J ≤ margin α / 16384) (hκ : 4*κ ≤ tolerance α)
    (hU : 0 ≤ U) (hB : 1 ≤ B) (hF : 0 < F) (hF' : 500*(2*U)*F*C ≤ B)
    (hprice : Bridge.Relative.Bound ν (tolerance α/4) 6 F)
    (hq : ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {c : Site} {J₀ P S Λ V : Finset Site}
      (t : Grid ν R N) (G : Gap c R S) (σ : SpinConfiguration 2)
      (X Z : ℝ) (Y₀ Y : Panel),
      let μ := volumeLaw betaChi Λ 0 σ
      let W := t.W G J₀
      t.Matches a C i → 1/G.width ≤ N^t.β → N^4 ≤ R →
      InRegion betaChi V μ → V ⊆ Λ → J₀ ∪ W ∪ P ⊆ V → Disjoint P W →
      Disjoint Y₀.support W → Y₀.Fits V Z → Y.Fits W Z →
      0 < X → X ≤ boxSum ν R → 0 ≤ Z → Z/X ≤ U * (precision t.α ν R t.r / boxSum ν R) →
      (∀ e : Set White.Sample,
        (∫ q in e, max (Centered.increment μ X V J₀ P W Y₀ q) 0 ∂White.law μ X) ≤
          N^10 * √((White.law μ X).real e)) →
      1 ≤ B → t.Prepared (2*U) B →
      1/N^4 ≤ cmi (Shell.H μ X V) (truth P) (truth J₀ ∪ Y₀.read) (truth W) →
        ∀ q : t.Visit (t.U G J₀), q.Withheld W μ X V J₀ P Y₀ Y B) :
    a.shell ν C U κ := by
  have hf : step J ≤ tolerance α := by
    unfold tolerance separation
    linarith only [hs,hh]
  filter_upwards [eventually_prepared h.pos h.small hh hf C (2*U) B (by positivity), hq]
    with N hprep hv
  intro R i c J₀ P S Λ V t G σ X Z Y₀ Y μ W hm hw hr hμ hΛ hV hp hy' hy₀ hy hx hx' hz hu he
  have p := hprep t hm.growth hm.constant hm.steps hr
  have hd : precision t.α ν R t.r / boxSum ν R ≤ whitePrice ν t.α R t.r := by
    simpa only [one_mul] using t.precision_bound (F := 1) (r := R) (by rw [one_mul])
  have hu' : 2*Z/X ≤ 2*U * whitePrice ν t.α R t.r := by
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hd hU)) zero_le_two
  exact t.replaced_of_withheld G σ hF (by rw [hm.growth]; exact hprice) p
    (by rw [hm.steps,hm.growth]; exact hs) (by rw [hm.constant]; exact hF')
    (by rw [hm.growth]; exact hκ) hμ hΛ hw hV hp hy₀ hy hy' hx hz hu'
    (hv t G σ X Z Y₀ Y hm hw hr hμ hΛ hV hp hy' hy₀ hy hx hx' hz hu he hB p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
