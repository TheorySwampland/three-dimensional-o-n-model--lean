module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Stop

/-! Select the permitted sensor error before the finite alphabet, the period and the frequency are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical NonGaussian Reference Filter MeasureTheory Real Network Network.Diagram Cut
open Magnetic.Word.Geometry (scene Accurate Ready)
open Network.Flow.Mark (Book)
open Survey (shell thickness panel)
open Meet.Mixing (mean Interior)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (iterate)
open Meet.Terminal (rule)
open Chain.Scale.Report.Gain.Carrier (reader)
open scoped Classical Topology

variable {ν : Collision.State} (hν : IsFreeBoundaryState betaChi ν)

def Setup (hν : IsFreeBoundaryState betaChi ν) (η : ℝ) :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} {m g : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    (hK : Meet.Mixing.Interior K), 1 < width m → 8 ≤ g → Magnet.Correct ν ψ e ξ τ →
    ∃ d ≥ 1, ∃ U ≥ (1:ℝ), ∃ V ≥ (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ {L : ℕ} (P : Recovery.Letter.Sensor (A × Tag.Bits) 0 L), d ≤ L → Chain.Admissible ν ψ e ξ τ P →
      (∀ k, k+1 ≤ j → ∀ H ≥ 4, (iterate (rule hK) P k).output.Small H (domain H) η) →
      ∀ {κ : Type} {F : Flow.Frame κ} (b : Book κ) (t : F.Tone) {ε z δ T : ℝ}
        {B : ℕ} {R : Spacing} (w : Contact.Words t),
      b.unit.val ≤ 1 → Ready ε t j w → F.ratio.val = (B:ℝ) →
      (spacing T).val * width L = (Signal.step F j).val →
      (∀ u ∈ w, Accurate R T δ B (scene t) u) →
      δ * F.period ≤ (Signal.step F j).val → 0 ≤ δ →
      Contact.Parcel m g 0 j K (Contact.marks b t j w) → 0 < z →
      let X := panel K (shell m g (thickness 4 j)) (fun i a => z * Tag.mark i a)
        (Contact.marks b t j w)
      let Q := mean ((reader P).draw ν) X.sites
      X.Positive Q ∧ X.Restores Q (Short.raw hν b.unit R T B (scene t) w) j U V c

set_option maxHeartbeats 1500000 in
theorem setup (ht : Current.BoundedTwist) : ∃ η > (0:ℝ), Setup hν η := by
  obtain ⟨η,hη,C₁,hC₁,c₁,hc₁,h₁,h⟩ := Survey.experiment hν ht
  obtain ⟨C,hC,hcost⟩ := Cube.cost hν ht
  refine ⟨η,hη,?_⟩
  intro A _ _ _ _ ψ e ξ τ m g K hK hm hg hf
  obtain ⟨d,hd,U,hU,c,hc,D,hD,h₂⟩ := Magnet.menu hν ht hf hm hg 0 K
  refine ⟨d,hd,C*(2*U),one_le_mul_of_one_le_of_one_le hC (by linarith),
    C*U,zero_le_one.trans (one_le_mul_of_one_le_of_one_le hC hU),c,hc,?_⟩
  filter_upwards [eventually_ge_atTop 40,Contact.thick m,h₁,h₂,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*D+c+1)]
    with j hj hth hδ hmenu hj'
  intro L P hl hp hs κ F b t ε z δ T B R w hτ hw hB ha hr he hn hparcel hz
  have hg' : 0 < g := by omega
  have hh : 40 ≤ thickness 4 j :=
    (hj.trans (le_max_right ..)).trans (le_self_pow₀ (by omega) (by decide))
  have h₃ := h hK P hm hg' hparcel hp.2.1 Tag.mark
    (fun i x => (Tag.abs_mark i x).le) hth.2
    (fun i => hs _ (hparcel.stop hm hg' hth.1 i) _ hth.2)
  exact restore hν hC hcost hU hτ hw hB hm hg' ha hr he hn hparcel hh
    (hmenu.2 P hl hp hparcel) hD hc h₃.1 (h₃.2 z hz)
    (by exact_mod_cast (by omega : 1 ≤ j)) hδ hj'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
