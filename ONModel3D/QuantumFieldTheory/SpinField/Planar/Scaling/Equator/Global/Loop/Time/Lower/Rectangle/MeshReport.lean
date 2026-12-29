module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
import Mathlib.Tactic.FinCases

/-! The two screening records use the full finite plane as their
common base and fit in the same free box as the original digit pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Finset Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi boxSum)
open Plane (place layer)
open Prior.Square (below)
open Window
open Ramp (Panel truth)
open Recovery.Block.Screen (region)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)

private theorem layer_rect (n : ℕ) :
    rect (![0,-(n:ℤ),-(n:ℤ)], ![0,n,n]) = (layer n).image place := by
  ext x
  constructor
  · intro hx
    have h := mem_rect.mp hx
    have hx₀ : x 0 = 0 := le_antisymm (h 0).2 (h 0).1
    let a : Sweep.Site := ![x 1,x 2]
    have ha : a ∈ layer n := by
      apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i
      · exact Finset.mem_Icc.mpr (h 1)
      · exact Finset.mem_Icc.mpr (h 2)
    refine mem_image.mpr ⟨a,ha,?_⟩
    funext i
    fin_cases i
    · exact hx₀.symm
    · rfl
    · rfl
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    apply mem_rect.mpr
    have h := Fintype.mem_piFinset.mp ha
    intro i
    fin_cases i
    · exact ⟨le_rfl,le_rfl⟩
    · exact Finset.mem_Icc.mp (h 0)
    · exact Finset.mem_Icc.mp (h 1)

theorem reports_on_mesh {ν : Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (ht : Tendsto t U atTop)
    (ω : ℕ → Circle × ℂ) (hω : ∀ i, (ω i).2 ∈ cell) {F G X : Set ℂ}
    (hF : Sweep.Window F) (hG : Sweep.Window G) (hX : Sweep.Window X) (ho : IsOpen X)
    (hFX : closure F ⊆ X) (hsep : Disjoint (closure F) (closure G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J → ∃ H : ℝ, 0 < H ∧ ∀ᶠ j in Light.mesh U,
      let N := exp (t j.1)
      let r := ⌊N/(J:ℝ)⌋₊
      let A := (test t ω F j.1 j.2.1).image place
      let B := (test t ω G j.1 j.2.1).image place
      let V := region A (800*r)
      let Z := (layer j.2.1).image place \ (A ∪ B)
      let E := (Ramp.White.table hν (boxSum ν r)).H
      V.image below ⊆ test t ω X j.1 j.2.1 ∧ V ⊆ box j.2.1 ∧
      ∃ Y W : Panel, Y.Fits V H ∧ W.Fits V H ∧ Disjoint Y.support W.support ∧
        cmi E (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε ∧
        cmi E (truth Y.support) (truth Z ∪ W.read) (truth A) ≤ ε := by
  obtain ⟨J₀,hJ₀,hs⟩ := sampled_support hF hX ho hFX
  obtain ⟨J₁,_,hrep⟩ := sampled_reports hν hF hG hsep hε
  refine ⟨max J₀ J₁,hJ₀.trans (le_max_left _ _),fun J hJ => ?_⟩
  obtain ⟨H,hH,hr⟩ := hrep J ((le_max_right _ _).trans hJ)
  refine ⟨H,hH,Light.eventually_mesh.mpr ?_⟩
  have hN : Tendsto (fun i => exp (t i)) U atTop := tendsto_exp_atTop.comp ht
  filter_upwards [hN.eventually hr] with i hi
  let A := (sites (ω i) (magnify (exp (t i)) F)).image place
  let V := region A (800*⌊exp (t i)/(J:ℝ)⌋₊)
  have hV := hs J ((le_max_left _ _).trans hJ) (exp (t i)) (exp_pos _) (ω i)
  filter_upwards [eventually_subset_box V] with n hn
  have h := hi (ω i) (hω i) (![0,-(n:ℤ),-(n:ℤ)], ![0,n,n])
  rw [layer_rect] at h
  exact Eventually.of_forall fun _ => ⟨hV,hn,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
