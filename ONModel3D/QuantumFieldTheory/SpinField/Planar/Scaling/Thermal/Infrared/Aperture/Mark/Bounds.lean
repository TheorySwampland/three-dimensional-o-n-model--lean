module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Prefix

/-! The hypotheses available before any strict growth estimate on
the second harmonic. All kernels use the indicated temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Newton.Contact (Roots)

structure Bounds where
  c : ℝ
  hc : 0 < c
  density : Density 1 c
  L : ℕ
  hL : 4 ≤ L
  T : ℝ
  hT : 0 ≤ T
  roots : Roots 1 T L
  η : ℝ
  C : ℝ
  hη : 0 < η
  hη' : η ≤ 1/4
  hC : 0 < C
  powers : Length.Return.Powers 1 η C
  meeting : Meeting 1
  K : ℝ
  hK : 0 < K
  hit : Clock.Bound K
  D : ℝ
  hD : 1 ≤ D
  record : ∀ b : Length.Band, ∀ j : ℕ, (2:ℝ)^j * m b ≤ 1 →
    Adaptive.Record (XY.freeState b) (3/2) D j
  triple : ∀ k : ℕ, ∃ U > (0:ℝ), ∀ b : Length.Band, ∀ j : ℕ,
    (2:ℝ)^j * m b ≤ 1 → k ≤ j → ∀ x y z : Site,
    (2:ℝ)^(j-k) ≤ ‖y-x‖ → (2:ℝ)^(j-k) ≤ ‖z-x‖ →
      fourPoint (XY.freeState b) y z x x ≤ U * leg b j * g b j

theorem bounds (ht : Current.BoundedTwist) : Nonempty Bounds := by
  obtain ⟨l,hl,K,R,hK,hR,h⟩ := Length.Remote.peaks ht
  obtain ⟨⟨hw⟩,⟨hm⟩,_,η,C,hη,hη',hC,hp⟩ := Length.data_of_prefix ht
    (h.ends (by omega)) hK.le hR (h.sources 1) hl
  obtain ⟨c,hc,hd⟩ := hw.density 1
  obtain ⟨F,hF,hr⟩ := (h.sources 1).roots hl
  have hi := zero_lt_one.trans_le hC
  have hg : Reheat.Growth η C⁻¹ C := by
    intro β hb r t hr hrt hmt
    obtain ⟨hl,hu,_⟩ := hp β hb r t hr hrt hmt
    have ht := positive (in_band hb) r
    exact ⟨(le_div_iff₀ ht).mp hl,(div_le_iff₀ ht).mp hu⟩
  obtain ⟨M,hM,hh⟩ := Clock.bound hl hF.le hr hd hc hg (inv_pos.mpr hi) hη hη'
  obtain ⟨W,hW,hw'⟩ := comparison hm hp hη hi hd hc
  obtain ⟨D,hD,hr'⟩ := history hd hc (zero_le_one.trans hW) hw'
  exact ⟨⟨c,hc,hd,l,hl,F,hF.le,hr,η,C,hη,hη',hi,hp,hm,M,hM,hh,D,hD,hr',
    three hd hc hg (inv_pos.mpr hi) hη hη'⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
