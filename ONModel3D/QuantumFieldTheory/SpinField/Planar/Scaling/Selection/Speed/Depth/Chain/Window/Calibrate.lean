module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Window.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Uniform

/-! The full-state marker calibrates one amplitude for all local free test measures. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Window

open MeasureTheory StatisticalMechanics Critical Filter
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Mesh.Root.Block (center width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Layer.Match.Stair
open Recovery.Letter
open NonGaussian (betaChi)
open Recovery.Layer.Match.Normalize (Slot)

variable {ν : State} {K A B α C : ℝ} {ψ : RealTest}

theorem single (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (hp : 0 < ψ 0) (hn : ∀ p, 0 ≤ ψ p) (e : Tag.Gain) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ t₀ →
    ∃ δ lo hi : ℝ, 0 < δ ∧ 0 < lo ∧ lo ≤ hi ∧
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → RealTest) (g : J → RealTest)
      (ξ : ℝ), 0 < ξ → ∀ᶠ m : ℕ in atTop,
      ∀ {l : ℕ} {z : ℝ} {D : Type} [Fintype D] (Q : Sensor (D × Tag.Bits) 0 l),
        1 ≤ l → Tag.Aligned l Q.read →
        (∫ σ, |Tag.average Q 0 σ - e.val * Real.sin (freq * Recovery.Layer.Match.magnetic (box l)
          (window ν l ψ) 0 σ)| ∂ν.toMeasure) ≤ δ →
        multiplier ν m l z ∈ Set.Icc (1/2:ℝ) 2 →
        ∃ b ∈ Set.Icc lo hi, ∀ {π : State}, Region π 0 (combine m l) 0 →
          (∫ σ, ‖b⁻¹ • Noise.vector ψ f g m z Q 0 σ -
            total ν 0 (combine m l) (Tag.menu ψ f) g Prod.snd 0 σ‖^2 ∂π.toMeasure) ≤ ξ := by
  obtain ⟨a,V,ha,hp'⟩ := profiles g hp hn
  obtain ⟨t₀,h₀,hm⟩ := matched r g ht ha V e.pos
  refine ⟨t₀,h₀,?_⟩
  intro freq hf hu
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,hm'⟩ := hm freq hf hu
  refine ⟨δ,lo/2,hi*2,hδ,half_pos hlo,?_,?_⟩
  · exact (half_le_self hlo.le).trans (hhi.trans (le_mul_of_one_le_right
      (hlo.le.trans hhi) one_le_two))
  intro I J _ _ f u ξ hξ
  let R := Slot (Option I × Fin 2) J
  let ε := ξ / (Fintype.card R + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨η,hη,hb⟩ := budget hlo hi he
  obtain ⟨W,hw⟩ := weights (Tag.menu ψ f) u
  have hw' := Filter.eventually_all.mpr
    (fun d : R => window_error g.free (bundle (Tag.menu ψ f) u d) hη)
  filter_upwards [hm' W (allowance C 2) η (allowance_nonneg ..) hη,hw'] with m hm₁ hm₂
  intro l z D _ Q hl hQ hnear hs
  let s := multiplier ν m l z
  have h₁ : 0 < s := (by norm_num : (0:ℝ) < 1/2).trans_le hs.1
  have h₂ : |s| ≤ 2 := (abs_of_pos h₁).trans_le hs.2
  obtain ⟨hx,hy⟩ := hp' l hl
  obtain ⟨c,hc,hr⟩ := hm₁ hl hx hy hQ.vector hQ.marker.bound hnear
  refine ⟨c*s,⟨?_,?_⟩,?_⟩
  · rw [div_eq_mul_one_div]
    exact mul_le_mul hc.1 hs.1 (by norm_num) (hlo.le.trans hc.1)
  · exact mul_le_mul hc.2 hs.2 h₁.le (hlo.le.trans hhi)
  intro π hπ
  have hv : Continuous (Noise.vector ψ f u m z Q 0) :=
    Noise.average_continuous hQ.vector.continuous ..
  refine (Stair.Single.integral_le (ξ := ε)
    ((hv.const_smul (c*s)⁻¹).sub (continuous_readings ..)) ?_).trans ?_
  · intro d
    let w := coefficient m (Tag.menu ψ f) u d
    let j := color J (Prod.snd : Option I × Fin 2 → Fin 2) d
    let v := bundle (Tag.menu ψ f) u d
    let X := fun σ => Noise.vector ψ f u m z Q 0 σ d
    let Y := Draw.target 0 l m (flat ν l) z w j 0
    let Z := field ν 0 (combine m l) v j 0
    have hx' : Continuous X := (continuous_apply d).comp hv
    refine hb (F := X) (G := Y) (H := Z) hc hs hx' (Draw.continuous_target ..)
      (continuous_field ..) ?_ (hm₂ d hπ.inside h₂ j)
    have hz (n : ℕ) : center 0 n 0 = 0 := by simp only [center,smul_zero,zero_add]
    have hfree : FreeExterior π (move 0 (box (3*width m*l))) := by
      simpa only [hz] using hπ.coarse (m := m) (l := l)
    simp only [X,Y,Noise.vector,Noise.average,Draw.target,hz]
    exact hr (multiplier_bound g hl h₂) hfree (hw m d) j
  · have hε : (Fintype.card R + 1:ℝ) * ε = ξ := mul_div_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans_eq hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Window
