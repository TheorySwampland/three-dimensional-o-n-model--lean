module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Identity
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Stationary tests on an analytic zero set. A hypothetical
sequence of exceptions would have a prepared lift. A single
uniform directional test on that lift excludes the entire refined
sequence. The flat case is tested in linear coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Module Reference
open scoped Topology

variable {X κ : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {h : X → κ → ℝ} {P : X → Prop}

def Tests (h : X → κ → ℝ) (P : X → Prop) : Prop :=
  ∀ {ι : Type} [Fintype ι] (π : (ι → ℝ) → X), AnalyticAt ℝ π 0 → π 0 = 0 → Along h π 0 P

theorem near_zero (ha : ∀ i, AnalyticAt ℝ (fun z => h z i) 0) (h₀ : h 0 = 0)
    (hp : Tests h P) : ∀ᶠ z in 𝓝 0, h z = 0 → P z := by
  by_cases he : ∀ᶠ z in 𝓝 0, h z = 0
  · let e := (finBasis ℝ X).equivFunL
    have hπ : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa using e.symm.continuous.tendsto 0
    have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
    have hg : ∀ᶠ y in 𝓝 0, (h ∘ e.symm) y = 0 := hπ.eventually he
    have hu : Along (h ∘ e.symm) id 0 (P ∘ e.symm) :=
      hp e.symm (e.symm.toContinuousLinearMap.analyticAt _) (map_zero _)
    filter_upwards [ht.eventually (near_zero_of_flat hg hu)] with z hz
    exact fun _ => by simpa using hz
  by_contra hn
  obtain ⟨x,hx,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨τ,_,ι,_,π,a,y,hπ,hπ₀,h₁,⟨b,hb,hb₀,hb'⟩,hy,hl⟩ :=
    principalize (x := x) (σ := id) ha h₀ he tendsto_id hx
  obtain ⟨r,K,hc⟩ := principal_of_germ h₁ hb hb₀ hb'
  have hs := (hp π hπ hπ₀).local_zero hc (by simpa using hc.radius)
  obtain ⟨n,hn,hv⟩ := ((hy.eventually hs).and hl).exists
  rw [hv] at hn
  exact hbad n hn

theorem identity {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : I → X → Y}
    (ha : ∀ i, AnalyticAt ℝ (fun z => h z i) 0) (h₀ : h 0 = 0)
    (hv : Reference.Vanishes h F) (hf : ∀ᶠ z in 𝓝 0, ∀ i, AnalyticAt ℝ (F i) z) :
    ∀ᶠ z in 𝓝 0, h z = 0 → ∀ i, F i z = 0 :=
  near_zero ha h₀ fun _ hp hz => hv.along hf hp hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
