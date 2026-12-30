module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The two endpoints are taken from the very same signed disk family.
Only the width and the lattice retain ultrafilters. The outer limit in
the magnetic test is the full positive ray required by Sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered

open IntegerCharge.Exponent.Fusion
open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function Critical Uniqueness
open scoped Classical Topology
open Selection.Threshold (Fiber)
open NonGaussian (betaChi)
open Signed (Sector Label)
open Mixing (averaged RegularHeat Order)
open Delete.Exterior (limits Motion System PointField represented represented_near)
open Wall.Separation

variable {ι : Type} {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ι} {j : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {R : Label Γ → Requirement P (U : Filter ι) (u ∘ j)}
  {H : Sector P Γ} {k : Label Γ} {W : Ultrafilter ℕ}
  {A : Frame P (U : Filter ι)} {G : Motion P} {J : ℕ} {B : ℝ}
  {Y : H.Family (Ratio.frame A G) R}

variable (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
  (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j ↑U atTop)
  (hw : (W : Filter ℕ) ≤ atTop) (ho : H.Planes Y k h (inside U W))
  (ho' : H.Cuts Y k h (inside U W))
  (hs : System A G (u ∘ j) J B) (hh : RegularHeat P)
  (hd : Order P (H.charge k))
  (hc : ∀ a, G.Charge (H.charge a) (H.adjoint a))
  (he : ∀ a, H.adjoint a = H.charge (Block.opposite a))
  (hu : ∀ a, terminal (H.charge a) (G.terminal 1) = P.ground (H.charge a))

include hν hS hj hw ho in
theorem grid_cuts : H.Cuts Y k h (inside U W) := by
  apply ho.cuts hν hS hj
  rw [inside,Weak.coe_join]
  exact width hw

include h hν hS hp hj hw hs hh hd hc he hu

include ho' in
theorem sources_of_cuts :
    Exclusion.Sources (U : Filter ι) (W : Filter ℕ) j h
      (fun z => averaged ((Y k).Q z)) (P.bottom (H.charge k)) := by
  have ht := Current.bounded_twist
  have hn := h.strict.tendsto_atTop.comp hj
  have hf := Primary.forward Y hs hn hh hu hc he k
  have hk := Primary.point_field Y hs hn hh hu hc he k
  have hr := Turn.invariant hs ht hn hh (hc k) hd (H.simple k) (hu k)
    (Y k).near hk (Y k).inner
  have ha := hs.axis hn hf
  obtain ⟨C,L,hx⟩ := ha.decay hk ht hn
  have hcmp := ha.compare hk ht hn
  have hg := (Y k).retained.grounded hn (Y k).point
  have hi : Average.Invariant (Ratio.frame A G) (H.charge k) :=
    .of_forall (Average.point_fixed hn hg hk hr)
  have hp' : H.Cuts Y k h ((distant U W).map Prod.snd) := by rwa [snd]
  have hm := Average.magnetic_of_cuts h hν hS hp hj ht (refine_all hw) hp' hi hcmp hx
  rw [distant,Weak.coe_join,inside,Weak.coe_join] at hm
  have hi' := (Y k).near.averaged (Delete.Exterior.lift hn)
  have hy := represented (Y k).outer
  have hf' := (Y k).far.averaged
  have hdec := hx.projected hn
  have hv := Distance.uniform hn hi' (represented_near (Y k).inner) hy (hcmp.projected hn)
  have hm' := hv.dyadic (Average.mass (Y k) hn hi)
  have hlim := refine_width (l := (U : Filter ι)) hw
  have hinner := width (l := (U : Filter ι)) hw
  have hv' : Distance.Uniform (U : Filter ι) (W : Filter ℕ) (u ∘ j)
      (fun z => averaged ((Y k).Q z)) := fun s h₁ ε h₂ =>
    (hv s h₁ ε h₂).mono fun _ h₃ => h₃.mono fun _ h₄ => h₄.filter_mono hinner
  obtain ⟨_,hbound⟩ := hdec.sourceBounds ht hn hy hi' hf'
  obtain ⟨α,D,hα,_,_,hgap⟩ := hs.inspect ht hn hh (hc k) (H.positive k).le hd
    (H.simple k) hf hk (Y k).inner hr hbound
  refine ⟨hj,magnetic h hS hj (Ultrafilter.of_le _) hv' (hm'.mono_left hlim) hm,
    .of_forall fun z => ?_,?_,fun s h₁ => (hf' s h₁).filter_mono hlim,
    ?_,?_⟩
  · rw [Mixing.error_averaged]
    norm_num
  · obtain ⟨b,hb,htest⟩ := hi'
    exact ⟨b,hb,fun s h₁ => (htest s h₁).filter_mono hlim⟩
  · exact ⟨_,C,L,hy.filter_mono hlim,hdec.positive,fun s h₁ X hX y h₂ h₃ => by
      obtain ⟨b,hb,htest⟩ := hdec.bound s h₁ X hX y h₂ h₃
      exact ⟨b,hb.mono_left hinner,htest⟩⟩
  exact ⟨α,D,hα,fun r s h₁ h₂ n h₃ => (hgap r s h₁ h₂ n h₃).filter_mono hlim⟩

include ho in
theorem sources :
    Exclusion.Sources (U : Filter ι) (W : Filter ℕ) j h
      (fun z => averaged ((Y k).Q z)) (P.bottom (H.charge k)) :=
  sources_of_cuts h hν hS hp hj hw (grid_cuts h hν hS hj hw ho) hs hh hd hc he hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered
end
