module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import Mathlib.Tactic.Positivity

/-! Recover the full finite log weight of a physical report from its
exponentially local potential. The same outside term is used at all
orders and its moments grow only polynomially in the box radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory NonGaussian Reference
open Meet.Reading (project positive Hilbert)
open Meet.Taylor (table)
open Real (log exp)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open scoped Classical

theorem potential_weight {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ κ : ℝ, ∀ hκ : 0 < κ, ∀ k : ℕ, 0 < k →
    ∀ d > (0:ℝ), ∀ D > (0:ℝ), ∃ B > (0:ℝ), ∃ b : ℕ, ∃ M > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} (hp : Lower p κ) (h : Homogeneous p) {o : Site} {L m n : ℕ}
      (P : Sensor A o L) (_ : ∀ j (v : Word A j), P.mass ν v = entries p (box j) v),
      (∀ j ≥ 4, P.Small j (domain j) δ) → 3*m ≤ 2*n → 4 ≤ n →
      ∀ f : (∀ r, Word A r → ℝ), Potential h f → Decays p (2*k) d D f →
      (table p (positive hp hκ) (box n \ box m)).mean
        (fun z => |boundary p (box n) (box m) (energy f n) z|^(2*k)) ≤ B*(1+(n:ℝ))^b ∧
      (table p (positive hp hκ) (box n)).mean (fun y =>
        |log (entries p (box n) y) - energy f n y -
          boundary p (box n) (box m) (energy f n) (project sdiff_subset y)|^k) ≤ M*exp (-(c*n)) := by
  obtain ⟨δ,hδ,hw⟩ := weight hν
  refine ⟨δ,hδ,?_⟩
  intro κ hκ k hk d hd D hD
  obtain ⟨C,hC,hb⟩ := layer_budget hd
  obtain ⟨D',hD',r,hr,hcost⟩ := energy_rate k hk hC hD hd
  obtain ⟨B,hB,b,M,hM,c,hc,hw'⟩ := hw κ hκ k hk (6*k) D' hD' r hr
  refine ⟨B,hB,b,M,hM,c,hc,?_⟩
  intro A _ _ _ p hp h o L m n P ha hs hm hn f hg hf
  have hk' : 2 ≤ 2*k := by omega
  have hm' : m ≤ n := by omega
  obtain ⟨he,hY,hY'⟩ := hb h hk' hD hf hm'
  let Y := reserve h f m n
  let X := (Hilbert.tests p).expand (box n) (energy f n) + Y
  obtain ⟨hi,hE⟩ := tail_moment Y (energy f n) hk hY
  obtain ⟨hl,hu⟩ := hcost n
  refine hw' hp P ha hm hn (energy f n) X hs ?_ (Potential.supplies h hd hk' hf hg hm)
    hi (hE.trans ((pow_le_pow_left₀ lpNorm_nonneg hY' k).trans hu))
  rw [word_moment (positive hp hκ) _ _ (show 0 < 2*k by omega),expand_energy h f n]
  exact (pow_le_pow_left₀ lpNorm_nonneg he _).trans hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
