module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Reduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The conditional information density as a combination of four
marginal densities of the free cube. A screening layer moves the bound for
its positive part to sets away from the wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Plane (sample)
open Volume
open Window
open Window.Ramp.Budget.Centered (increment)

variable {n : ℕ} {J P T S U V N : Finset Site} {C δ X : ℝ}

/-- Logarithm of the marginal density of the free cube. -/
def mark (n : ℕ) (S : Finset Site) (σ : Config) : ℝ := Real.log ((cube n).dens S σ)

/-- Conditional information density of P and T after J. -/
def gain (n : ℕ) (J P T : Finset Site) (σ : Config) : ℝ :=
  mark n (J ∪ P ∪ T) σ + mark n J σ - mark n (J ∪ P) σ - mark n (J ∪ T) σ

theorem continuous_gain : Continuous (gain n J P T) := by
  have h (S : Finset Site) : Continuous (mark n S) := (cube n).continuous_log S
  exact (((h _).add (h _)).sub (h _)).sub (h _)

theorem gain_info (h : Disjoint P T) (σ : Config) :
    gain n J P T σ = (cube n).info (J ∪ P) (J ∪ T) σ := by
  rw [Weight.info,union_eq,inter_eq h]
  rfl

theorem gain_congr {P' : Finset Site} (h : J ∪ P = J ∪ P') : gain n J P T = gain n J P' T := by
  funext σ
  unfold gain
  rw [h]

theorem gain_integrable : Integrable (gain n J P T) (sample n).toMeasure :=
  integrable continuous_gain _

theorem gain_negative (hj : J ⊆ box n) (hp : P ⊆ box n) (ht : T ⊆ box n) (h : Disjoint P T)
    (hδ : δ ≤ 1/2) (hδ' : 0 < δ) :
    Tame (sample n).toMeasure (fun σ => -gain n J P T σ) 2 δ := by
  have hc : Continuous fun σ => Real.exp (-gain n J P T σ) := Real.continuous_exp.comp
    continuous_gain.neg
  refine (Tame.of_exp gain_integrable.neg (integrable hc _) ?_).mono le_rfl zero_le_two hδ hδ'
  have he : (fun σ => Real.exp (-gain n J P T σ)) =
      fun σ => Real.exp (-(cube n).info (J ∪ P) (J ∪ T) σ) :=
    funext fun σ => by rw [gain_info h]
  change (∫ σ, Real.exp (-gain n J P T σ) ∂(sample n).toMeasure) = 1
  rw [he] at hc ⊢
  refine (cube_integral (S := (J ∪ P) ∪ (J ∪ T))
    (union_subset (union_subset hj hp) (union_subset hj ht)) hc ?_).trans
      ((cube n).expect_exp _ _)
  exact fun σ τ hs => congrArg (fun x => Real.exp (-x)) (info_depends _ (Subset.refl _) hs)

/-- Three correction terms, each with a normalized exponential, and the
gain between the inner set and the screening layer. -/
theorem gain_split (hV : neighborhood V ⊆ N) (hP : P ⊆ V) (hT : Disjoint T V) (σ : Config) :
    gain n J P T σ = gain n (J ∩ N) P (N \ V) σ + -gain n (J ∩ N) P (J \ N) σ +
      -gain n (J ∪ T) P (N \ V) σ := by
  have hvn : V ⊆ N := (subset_neighborhood V).trans hV
  let K := J ∩ N
  let E := N \ V
  let F := J \ N ∪ T
  have hF : Disjoint F V := disjoint_union_left.mpr
    ⟨disjoint_left.mpr fun x hx hv => (mem_sdiff.mp hx).2 (hvn hv),hT⟩
  have hz := info_zero (n := n) (V := V) (J := K ∪ E) (P := P) (Q := F) (hV.trans fun x hx => by
    by_cases hv : x ∈ V
    · exact mem_union_left _ hv
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,hv⟩))) hP hF σ
  rw [← gain_info (hF.mono_right hP).symm] at hz
  have hJ : K ∪ J \ N = J := by rw [union_comm]; exact sdiff_union_inter J N
  have e₁ : K ∪ P ∪ J \ N = J ∪ P := by rw [union_right_comm,hJ]
  have e₂ : K ∪ E ∪ P = K ∪ P ∪ E := union_right_comm ..
  have e₃ : K ∪ E ∪ F = J ∪ T ∪ E := by
    unfold F
    rw [← union_assoc,union_right_comm K E,hJ,union_right_comm]
  have e₄ : K ∪ E ∪ P ∪ F = J ∪ T ∪ P ∪ E := by
    rw [union_right_comm (K ∪ E),e₃,union_right_comm]
  have e₅ : J ∪ T ∪ P = J ∪ P ∪ T := union_right_comm ..
  unfold gain at hz ⊢
  change _ = (mark n (K ∪ P ∪ E) σ + mark n K σ - mark n (K ∪ P) σ - mark n (K ∪ E) σ) +
    -(mark n (K ∪ P ∪ J \ N) σ + mark n K σ - mark n (K ∪ P) σ - mark n (K ∪ J \ N) σ) +
    -(mark n (J ∪ T ∪ P ∪ E) σ + mark n (J ∪ T) σ - mark n (J ∪ T ∪ P) σ - mark n (J ∪ T ∪ E) σ)
  rw [e₄,e₂,e₃] at hz
  rw [e₁,hJ]
  rw [e₅] at hz ⊢
  linarith

theorem gain_reduce (hV : neighborhood V ⊆ N) (hN : N ⊆ box n) (hP : P ⊆ V) (hT : Disjoint T V)
    (hj : J ⊆ box n) (ht : T ⊆ box n) (hδ : δ ≤ 1/2) (hδ' : 0 < δ)
    (h : Tame (sample n).toMeasure (gain n (J ∩ N) P (N \ V)) C δ) :
    Tame (sample n).toMeasure (gain n J P T) (C+2+2) δ := by
  have hvn : V ⊆ N := (subset_neighborhood V).trans hV
  have hp : P ⊆ box n := hP.trans (hvn.trans hN)
  have hE : Disjoint P (N \ V) := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 (hP hx)
  have hJ : Disjoint P (J \ N) := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp hy).2 (hvn (hP hx))
  have h₁ := gain_negative (J := J ∩ N) (T := J \ N) (inter_subset_left.trans hj) hp
    (sdiff_subset.trans hj) hJ hδ hδ'
  have h₂ := gain_negative (J := J ∪ T) (T := N \ V) (union_subset hj ht) hp
    (sdiff_subset.trans hN) hE hδ hδ'
  have hs := (h.add h₁).add h₂
  rwa [← funext (gain_split (n := n) (J := J) hV hP hT)] at hs

/-- The bound for the observed table gives the one for the free cube. -/
theorem gain_local (hu : neighborhood U ⊆ box n) (hj : J ⊆ U) (hp : P ⊆ U) (ht : T ⊆ U)
    (h : Tame (Window.Ramp.White.law (sample n) X) (increment (sample n) X U J P T blank) C δ) :
    Tame (sample n).toMeasure (gain n J P T) C δ := by
  have hν : ResamplesWindow betaChi U (sample n) :=
    ((Window.Ramp.Budget.Density.in_region _ hu :
      LayerBridge.Surface.InRegion betaChi U (sample n)) _ (Subset.refl _)).window
  have hn : U ⊆ box n := (subset_neighborhood U).trans hu
  have hs := Window.Ramp.White.spin_law X (sample n)
  refine Tame.pull hs gain_integrable (h.dominate
    (hs.integrable_comp_of_integrable gain_integrable) ?_)
  filter_upwards [dens_match hν (union_subset (union_subset hj hp) ht) hn X,dens_match hν hj hn X,
    dens_match hν (union_subset hj hp) hn X,dens_match hν (union_subset hj ht) hn X]
      with p h₁ h₂ h₃ h₄
  unfold increment
  rw [blank_tags]
  dsimp only
  rw [h₁,h₂,h₃,h₄]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
