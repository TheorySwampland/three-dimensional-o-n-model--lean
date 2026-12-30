module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Emission
import Mathlib.Tactic.Positivity

/-! A common analytic radius for the magnetic entries, with Borel
dependence on the labels. The unrestricted formal representatives
are only used to prove that the compact fibers are nonempty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Terminal Selection.Projection Extension
open UniqueCFT.Rigidity.Arc (complexSeries complexSeries_constant)

variable {ι α β Ω : Type} [Fintype ι] {T : Observation ι α}
    {z : Ω → α} {P : Ω → Formal ι}

/-- The norm bound comes from continuous linear combinations of all
the labels. The final representative is free to vary with the label. -/
private theorem common_box {F : ι → Formal ι} (h : Bounded T z (fun _ => 1))
    (hj : Linear.JetReading F T) (hi : Geometric.IsolatedConverges F)
    (ht : AnalyticProbe F) (hp : ∀ t, Agrees F T (z t) (P t)) :
    ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∀ t, Admits F (fun d => C*D^d.degree) (P t) := by
  let : TopologicalSpace Ω := ⊥
  let : DiscreteTopology Ω := ⟨rfl⟩
  obtain ⟨R,hr⟩ := retraction (fun _ : Ω => 1)
  have hj' := combine_jets z (integrate R) hj
  have hs := Extension.trace hi (h.growth hr) hj'
  obtain ⟨p,hc,ha⟩ := (combine_continuous z (integrate R) (integrate_continuous R)).choose hj'
  obtain ⟨C,hC,D,hD,hu⟩ := Extension.uniform hc (fun x => (ha x).descent ht hs)
  refine ⟨C,hC,D,hD,fun t => ?_⟩
  obtain ⟨q,hq,hb⟩ := hu (sample t) (sample_bound t)
  have he : Agrees F (combine T z (integrate R)) (sample t,[]) (P t) := by
    intro a hl n hf
    rw [h.sample_lift hr a t,Complex.ofReal_one,map_one,one_mul]
    exact hp t a hl n hf
  exact ⟨q,he.sub ((ha (sample t)).congr hq),hb⟩

variable [MeasurableSpace Ω] [DecidableEq ι]
    {O : Observation ι β} {F : ι → MvPowerSeries ι ℝ}

theorem measurable_box (h : Bounded T z (fun _ => 1))
    (hm : ∀ w : List ι, Measurable fun t => T.seed (w.foldl T.shift (z t)))
    (hj : Linear.JetReading (fun i => complexSeries ι (F i)) T)
    (hO : Discrete F O) (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hg : Branch.Growth O)
    (hp : ∀ t, Agrees (fun i => complexSeries ι (F i)) T (z t) (P t)) :
    ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∃ q : Ω → Formal ι,
      (∀ d, Measurable fun t => MvPowerSeries.coeff d (q t)) ∧
      (∀ t, P t - q t ∈ forceIdeal (fun i => complexSeries ι (F i))) ∧
      ∀ t d, ‖MvPowerSeries.coeff d (q t)‖ ≤ C * D^d.degree := by
  have h₀ (i) : MvPowerSeries.constantCoeff (complexSeries ι (F i)) = 0 := by
    rw [complexSeries_constant,hz,Complex.ofReal_zero]
  have hi := Extension.isolated hg (hO.marker hd) h₀ hO.reading.jets
  obtain ⟨C,hC,D,hD,hu⟩ := common_box h hj hi (hO.probe hz hd hg) hp
  exact ⟨C,hC,D,hD,choose_box hm hp (B := fun d => C*D^d.degree) (fun _ => by positivity) hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
