module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio

/-! A long interval with bounded harmonic ratio would select a
single thermal law with a strictly negative fourth cumulant and
a surviving charge-two collision. Both physical rescalings return
to the normalization of this same law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical
open Collision (DoubleCollision repeated)
open Collision.Fusion (Slope near far)
open FirstZero.Orbit (Cycle)

variable {D c : ℝ}

theorem Return.estimate (D : ℝ) (ρ : Slope) : Return.TwoScale D ρ :=
  Return.two_scale (Return.patch D ρ) (Return.triple D ρ)

theorem recurrent_of_not_noPlateau (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (h : Meeting D) (hg : WindowGap D) (hbad : ¬ NoPlateau) :
    ∃ (P : FieldLaw 2) (q : Cycle) (ε : ℝ), Return.Origin D P ∧
      Return.Returns P q ∧ NonGaussian.fourthCumulant P first (fun _ => plateau) < 0 ∧
      0 < ε ∧ (∀ d : ℕ, 10 ≤ d → ε ≤ repeated P 2 (near d) (far d)) ∧ ¬ DoubleCollision P := by
  obtain ⟨M,_,hcomp⟩ := h.comparison hc hd
  obtain ⟨s,F,ε,hF,hε⟩ := Return.positive_family hD hc hd h hcomp hg hbad
  obtain ⟨q,hq⟩ := hF.exists_return hc hd
  obtain ⟨a,ha,hdef⟩ := hg.deficit
  have ho := hF.origin q.main
  exact ⟨_,q,ε,ho,hq,neg_pos.mp (ha.trans_le (hdef _ ho.inWindow)),hε.pos,
    hε.lower _,hε.not_double _⟩

/-- It suffices that a single sequence of reflected squares gets
arbitrarily small on each strictly non-Gaussian returning law. -/
theorem noPlateau_of_small (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (h : Meeting D) (hg : WindowGap D)
    (hs : ∀ P : FieldLaw 2, Return.Origin D P →
      NonGaussian.fourthCumulant P first (fun _ => plateau) < 0 →
      ∀ q : Cycle, Return.Returns P q → ∀ ε > (0 : ℝ),
        ∃ d : ℕ, 10 ≤ d ∧ repeated P 2 (near d) (far d) < ε) : NoPlateau := by
  by_contra hbad
  obtain ⟨P,q,ε,ho,hr,hn,hε,hl,_⟩ := recurrent_of_not_noPlateau hD hc hd h hg hbad
  obtain ⟨d,hd',hsmall⟩ := hs P ho hn q hr ε hε
  exact hsmall.not_ge (hl d hd')

theorem noPlateau_of_double (hw : Wire.Input) (h : Meeting 1) (hg : WindowGap 1)
    (hs : ∀ P : FieldLaw 2, Return.Origin 1 P →
      NonGaussian.fourthCumulant P first (fun _ => plateau) < 0 →
      ∀ q : Cycle, Return.Returns P q → DoubleCollision P) : NoPlateau := by
  obtain ⟨c,hc,hd⟩ := hw.density 1
  by_contra hbad
  obtain ⟨P,q,_,ho,hr,hn,_,_,hno⟩ := recurrent_of_not_noPlateau one_pos hc hd h hg hbad
  exact hno (hs P ho hn q hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
