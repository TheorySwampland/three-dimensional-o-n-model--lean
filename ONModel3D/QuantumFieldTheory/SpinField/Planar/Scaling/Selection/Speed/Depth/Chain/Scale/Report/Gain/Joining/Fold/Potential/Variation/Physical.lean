module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical

/-! Apply the marked exchange and the true report to every large finite panel on the same free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Filter MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Tier (Route duo)
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update (Layers)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring (Step)
open Recovery.Layer.Band.Tree (grouped)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η e : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem physical (hν : IsFreeBoundaryState betaChi ν)
    (hη : η ≤ (display hν).choose) (m d k : ℕ) (hk : 2 ≤ k) (he : 0 < e) (D : ℝ) :
    ∃ ρ > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        (hh : Homogeneous z) {H V : Layers A},
        Step ν hc q z η → Decays q (input d k) e D H →
        Decays q (input d k) e D V →
        ApproxShifts hh hz k ρ (exp (((charge d:ℝ)+6)*ρ*N)) (exp (-(ρ*N)))
          ((Hilbert.tests z).expand (box N) (defect hc hq N d H V)) := by
  obtain ⟨c,hc,C,hC,hf⟩ := (display hν).choose_spec.2
  obtain ⟨ρ,hρ,hp⟩ := place m k d he hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hp] with N hN A _ _ _ _ q z K hi hq hz hh H V hs hH hV
  obtain ⟨P,s,h⟩ := hN
  obtain ⟨l,a,w,hl,hw⟩ := h.frame (by omega)
  obtain ⟨R,F,O,κ,ε,hε,hF,hO,ho⟩ := hs.reported
  let r := Route.last (Meet.Terminal.rule hi 0)
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  have hread : Reads (duo (grouped F m) J) O (b ∘ Prod.snd) := by
    rw [ho]
    exact reads_last t.channel _
  have ho' := hf hF hO J b hs.homogeneous (hε.trans hη) hread
  have hv := ho'.frame hc hC.le h.barrier hl
  have hI : (P.reserve+1)*Actual.Update.Fibre.order (d+1) k = input d k := by
    rw [h.exact,input]
  rw [← hI] at hH hV
  have hturn := finite_turn t rfl hq hz hs.homogeneous hh hv he h.size hH hV h.tail h.room hw
  exact (hturn.approximate hk hρ).mono le_rfl h.price h.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
