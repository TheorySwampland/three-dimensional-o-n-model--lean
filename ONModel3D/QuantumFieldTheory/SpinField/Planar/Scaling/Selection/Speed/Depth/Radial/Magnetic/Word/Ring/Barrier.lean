module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Centered

/-! The physical exchange at depth one gives a real exterior
screen uniformly in the location of the inner cutoff. The tested
pairing is under the original stationary output marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open Recovery.Layer.Band.Tree (combine extract extra glue extract_glue extra_glue glue_extract
  outer group)
open Recovery.Letter (Word)
open Meet.Separation (Outside transition)
open UniqueCFT.Report (Law)
open Critical Finset
open scoped Classical

variable {A H : Type} [Fintype A] [Fintype H] {p n N : ℕ}

open Recovery.Layer.Band (observed)
open Recovery.Layer.Band.Tree (word pair root word_measurable)
open Meet.Separation (origin history remote measurable_history measurable_remote)
open MeasureTheory ProbabilityTheory
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    {r k : ℕ} (K : Site → Word H r → Law A) (q : Measure (Site → H))

open Reference (Letters entries)
variable [IsProbabilityMeasure q] (z : Letters A) (hz : (pair K q).map Prod.snd = z.toMeasure)
    (b : Law A)

open WordJet.Shield (mix)

set_option maxHeartbeats 650000 in
include hz in
theorem contrast (hp : p ≤ n) (hn : n ≤ N) {B δ : ℝ} (hB : 0 ≤ B)
    (h : mix univ (distribution (hide b p K) q (combine p r) n N) Prod.fst swap δ) :
    Contrast z p n N hn B (B * δ) := by
  intro F G hF hG hc
  have hn₀ : ∀ t, 0 ≤ distribution (hide b p K) q (combine p r) n N t :=
    fun _ => measureReal_nonneg
  have he := exchange_centered (p := distribution (hide b p K) q (combine p r) n N)
    (u := inside K p F)
    (v := fun y (x : Word A n × Outside (Word H r) n N) => beyond K G y x.2)
    hn₀ h hB (inside_bound K hF p) (fun y x => beyond_bound K hG y x.2)
    (centered_score K q z hz b hp hn F hc)
  exact (congrArg abs (tested K q z hz b hp hn F G)).symm.trans_le he

open Filter
open Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open NonGaussian StatisticalMechanics
open Meet.Restart.Tagged (Visits)

theorem bound {c C T : ℝ} (hC : 0 < C) (hc : 0 < c) (hT : 0 < T)
    {D n : ℕ} (hd : D ≤ n) :
    2*T*(4*(2*(C*(1+((4*n:ℕ):ℝ))^2 * Real.exp (-(c*(((4*n:ℕ):ℝ) - ((D/2:ℕ):ℝ))))))) ≤
      T * (256*C * Meet.Reading.Orbit.weight 2 n * Real.exp (-c)^n) := by
  have he : ((D/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show D/2 ≤ n by omega)
  have hx : 1 + ((4*n:ℕ):ℝ) ≤ 4 * ((n:ℝ)+1) := by push_cast; linarith
  have hr : Real.exp (-(c*(((4*n:ℕ):ℝ)- ((D/2:ℕ):ℝ)))) ≤ Real.exp (-c)^n := by
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  unfold Meet.Reading.Orbit.weight
  calc
    _ ≤ 2*T*(4*(2*(C*(4*((n:ℝ)+1))^2 * Real.exp (-c)^n))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 750000 in
theorem barrier {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ > (0:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
      [StandardBorelSpace A] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A)
      {η : ℝ}, η ≤ δ → Visits ν η v.interior v.q → Exterior.Barrier v := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := physical hν ht
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ m Q Δ v η hη hv
  let b := v.K.rule (fun _ => Classical.choice (inferInstance : Nonempty A))
  refine ⟨256*C,by positivity,Real.exp (-c),Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith),?_⟩
  filter_upwards [Filter.eventually_ge_atTop 17] with n hn D hd T hT f hf
  have hx := h v.interior v.q hη hv 0 (D/2) (4*n) (4*(n+1))
    (by omega) (by omega) (by omega) b
  refine (probe (v := v) (D := D) (n := n) (contrast (Meet.Terminal.rule v.interior)
    v.q.toMeasure v.q (Meet.Terminal.output v.interior v.fixed).eq b (by omega) (by omega)
    (show 0 ≤ 2*T by positivity) hx) f hf).trans ?_
  exact bound hC hc hT hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
