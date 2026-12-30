module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Label.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Label.Marker

/-! The sampled amplitude can be fixed up to a prescribed relative tolerance before choosing the fine sensor or either grid width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label

open Critical (RealTest)
open NonGaussian (betaChi)
open MeasureTheory StatisticalMechanics Filter
open Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Layer.Match
open Recovery.Letter (Sensor)
local notation "Ω" => SpinConfiguration 2
variable {ν : State} {α C K A B e η : ℝ} {ψ : RealTest}

theorem sampled (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (he : 0 < e) (hη : 0 < η) :
    ∃ t₀ > (0:ℝ), ∀ t > (0:ℝ), t ≤ t₀ →
    ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∃ l₀ : ℕ, ∀ W ξ : ℝ, 0 < W → 0 < ξ →
      ∀ᶠ m : ℕ in atTop, ∀ {l : ℕ} {o : Site} {D : Type} [Fintype D]
        {P : Sensor D o l} {H : Fin 2 → D → ℝ} {F : Fin 2 → Ω → ℝ},
        1 ≤ l → l₀ ≤ l → Stair.Marked ν ψ e t δ P H F →
        ∃ c : ℝ, |c-a| ≤ a*η ∧ ∀ {z : ℝ} {π : State} {i : Site} {w : Site → ℝ},
          |Stair.multiplier ν m l z| ≤ 2 →
          Stair.Region π o (combine m l) i →
          (∀ d ∈ box m, |w d| ≤ W/(width m:ℝ)^3) → ∀ j : Fin 2,
          (∫ σ, Draw.error (grouped P m) i (Draw.reading m H z w j)
            (fun τ => c * Draw.target o l m (Stair.flat ν l) z w j i τ) σ ∂π.toMeasure) ≤ ξ := by
  obtain ⟨b,V,t₀,ht₀,hh⟩ := amplitudes r g h₀ hn he hη
  refine ⟨t₀,ht₀,?_⟩
  intro t ht' ht''
  obtain ⟨a,ha,δ,hδ,l₀,ha'⟩ := hh t ht' ht''
  refine ⟨a,ha,δ,hδ,l₀,?_⟩
  intro W ξ hW hξ
  have hT := Stair.allowance_nonneg C 2
  obtain ⟨N,hN,hr⟩ := replacement r g ht (125*W) (a*η+a) V hT
    (show 0 < ξ^2/4 by positivity)
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.mp hr
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.mp ha'
  filter_upwards [eventually_ge_atTop p₀,eventually_ge_atTop (q₀*N),
    Draw.eventually_cost g W hT (show 0 < ξ^2/2 by positivity)] with m hm hq hcost
  intro l o D _ P H F hl hl' hP
  have hq' : q₀ ≤ width m/N :=
    (Nat.le_div_iff_mul_le (by omega : 0 < N)).mpr (by unfold width; omega)
  obtain ⟨hu,n,hn₁,hn₂,hc⟩ := hq₀ _ hq' hl hl' hP.symmetry hP.near
  obtain ⟨p,hmp,hp,hw⟩ := enlarged hN hn₁ hn₂
  rw [← hw] at hc
  let U := Recovery.Layer.Match.magnetic (box l) (Stair.flat ν l)
  let c := ratio betaChi (box (width p/N*l)) F U
  have hc' : |c-a| ≤ a*η := hc.2
  have hb : |c| ≤ a*η+a := by
    calc
      _ = |c-a+a| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hc' (abs_of_pos ha).le)
  refine ⟨c,hc',?_⟩
  intro z π i w hz hπ hw' j
  refine hP.marker.absolute hξ hP.symmetry.continuous
    (continuous_const.mul (Draw.continuous_target o l m (Stair.flat ν l) z w j i))
    (hcost hl (Stair.multiplier_bound g hl hz) hw') ?_
  have hs := (hp₀ p (hm.trans hmp)).2.2 hl hu hP.symmetry hP.marker.bound hc.1 hb
    (larger_multiplier g hmp hl hz) (larger_region hp hπ)
    (pad_bound hW hp hw') j
  simp_rw [coarse_pad hmp,coarse_sub] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label
end
