module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Law
import Mathlib.Tactic.Linarith

/-! Invariant functions of the spins give invariant vectors of the
letters, when the sensor commutes with the action. The probabilities of
words are used, so the invariance passes to the limit of the letter laws
and the limit lies in the invariant centred subspace of the model. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2
open Filter Finset
open Letter.Packet.Field (Model)
open LocalTest (regular)
open Meet.Reading (event measurable_event mark)
open Meet.Restart.Layer (Cubic)
open Recovery.Letter.Restart.Symmetry (Group3 site digit)
open scoped Topology

section word
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} {F : Ω → ℝ}

theorem word_mass (h : Reported ν p P κ δ) (hF : Supported R F) (n : ℕ) (y : Word A n) :
    ⟪(Hilbert.tests p).word (box n) y,h.vector fun _ => F⟫ = ∫ σ, P.weight y σ * F σ ∂ν.toMeasure := by
  let V := h.vector fun _ => F
  have hl : Local n fun _ : Site → A => F :=
    (local_spins hF.measurable hF.bounded.choose_spec).mono (Nat.zero_le n)
  have h₁ := h.localize_vector hl
  rw [localize_expand] at h₁
  have he : (Hilbert.tests p).expand (box n) (fun x => if y = x then 1 else 0) =
      (Hilbert.tests p).word (box n) y := by
    simp [Meet.Reading.Tests.expand,ite_smul]
  have h₂ := congrArg (fun f => ⟪(Hilbert.tests p).expand (box n) (fun x => if y = x then 1 else 0),f⟫) h₁
  simp only [expand_pair,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true] at h₂
  rw [mul_inv_cancel_left₀ (h.entries_pos _ y).ne'] at h₂
  rw [h₂,← h.mass n y]
  exact P.posterior_mean ν y F

theorem word_turn (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ) (hF : Supported R F)
    (g : Group3) {φ : Equiv.Perm A}
    (hP : ∀ σ i a, (P.read (turn g σ) (site g.1 i)).mass (φ a) = (P.read σ i).mass a)
    (hi : ∀ σ, F (turn g σ) = F σ) (n : ℕ) (y : Word A n) :
    ⟪(Hilbert.tests p).word (box n) (fun i => φ.symm (y (digit g.1 n i))),h.vector fun _ => F⟫ =
      ⟪(Hilbert.tests p).word (box n) y,h.vector fun _ => F⟫ := by
  rw [word_mass h hF,word_mass h hF]
  have ht := turn_law hν g
  have h₁ := integral_map ht.measurable.aemeasurable
    ((P.weight_test y).1.mul hF.measurable).aestronglyMeasurable (μ := ν.toMeasure)
  rw [ht.map_eq] at h₁
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h₁.symm
  change P.weight _ σ * F σ = P.weight y (turn g σ) * F (turn g σ)
  rw [hi]
  refine congrArg (· * F σ) ?_
  change (∏ i : ↥(box n), (P.read σ i.val).mass (φ.symm (y (digit g.1 n i)))) =
    ∏ i : ↥(box n), (P.read (turn g σ) i.val).mass (y i)
  refine Fintype.prod_equiv (digit g.1 n) _ _ fun i => ?_
  have h₂ := hP σ i.val (φ.symm (y (digit g.1 n i)))
  rw [Equiv.apply_symm_apply] at h₂
  exact h₂.symm

theorem word_mean (h : Reported ν p P κ δ) (hF : Supported R F) :
    ⟪(Hilbert.tests p).one,h.vector fun _ => F⟫ = ∫ σ, F σ ∂ν.toMeasure := by
  have hl : Local 0 fun _ : Site → A => F := local_spins hF.measurable hF.bounded.choose_spec
  rw [← Feedback.expand_one p ∅,pair_expand h hl]
  simp only [one_mul]
  exact moment_joint P hF.measurable (fun x => x) measurable_id

end word

section model
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

private theorem operator_word (g : Group3) (n : ℕ) (y : Word A n) :
    v.U.operator g ((Hilbert.tests v.q).word (box n) (v.U.pattern g n y)) =
      (Hilbert.tests v.q).word (box n) y := by
  have hs : v.U.act g ⁻¹' event (box n) (v.U.pattern g n y) = event (box n) y := by
    have h₁ := v.U.event_inv g⁻¹ n (v.U.pattern g n y)
    rwa [inv_inv,← v.U.pattern_mul,mul_inv_cancel,v.U.pattern_one] at h₁
  refine Lp.ext ((v.U.operator_ae g _).trans ?_)
  have h₂ : ⇑((Hilbert.tests v.q).word (box n) (v.U.pattern g n y)) =ᵐ[v.q.toMeasure]
      (event (box n) (v.U.pattern g n y)).indicator fun _ => (1:ℝ) :=
    indicatorConstLp_coeFn (hs := measurable_event _ _) (hμs := measure_ne_top _ _)
  have h₃ : ⇑((Hilbert.tests v.q).word (box n) y) =ᵐ[v.q.toMeasure]
      (event (box n) y).indicator fun _ => (1:ℝ) :=
    indicatorConstLp_coeFn (hs := measurable_event _ _) (hμs := measure_ne_top _ _)
  refine ((v.U.preserves g).quasiMeasurePreserving.ae_eq_comp h₂).trans (EventuallyEq.trans ?_ h₃.symm)
  refine .of_forall fun x => ?_
  rw [← hs]
  rfl

theorem operator_fixed {W : Hilbert v.q} (g : Group3)
    (h : ∀ n y, ⟪(Hilbert.tests v.q).word (box n) (v.U.pattern g n y),W⟫ =
      ⟪(Hilbert.tests v.q).word (box n) y,W⟫) : v.U.operator g W = W := by
  have hq := model_positive v
  have hb (n : ℕ) : (Hilbert.sample v.q hq).localize (box n) (v.U.operator g W) =
      (Hilbert.sample v.q hq).localize (box n) W := by
    rw [localize_expand,localize_expand]
    refine congrArg _ (funext fun y => congrArg₂ (· * ·) rfl ?_)
    have h₁ : ⟪v.U.operator g ((Hilbert.tests v.q).word (box n) (v.U.pattern g n y)),v.U.operator g W⟫ =
        ⟪(Hilbert.tests v.q).word (box n) (v.U.pattern g n y),W⟫ := by
      let E : Hilbert v.q →ₗᵢ[ℝ] Hilbert v.q := Lp.compMeasurePreservingₗᵢ ℝ (v.U.act g) (v.U.preserves g)
      exact E.inner_map_map ((Hilbert.tests v.q).word (box n) (v.U.pattern g n y)) W
    rw [operator_word] at h₁
    exact h₁.trans (h n y)
  exact tendsto_nhds_unique (full_localize hq _) ((full_localize hq W).congr fun n => (hb n).symm)

/-- Invariant centred vectors of the laws give an invariant centred limit. -/
theorem follows_symmetric {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → Letters A} {V : ∀ i, Hilbert (p i)}
    {x : regular v.fixed} (hp : Words l p v.q) (h : Follows l p v.q V x.val)
    (hw : ∀ g, ∀ᶠ i in l, ∀ n y, ⟪(Hilbert.tests (p i)).word (box n) (v.U.pattern g n y),V i⟫ =
      ⟪(Hilbert.tests (p i)).word (box n) y,V i⟫)
    (hz : ∀ᶠ i in l, ⟪(Hilbert.tests (p i)).one,V i⟫ = 0) : x ∈ v.U.Sym v.fixed := by
  refine ⟨?_,fun g => Subtype.ext (operator_fixed v g fun n y => ?_)⟩
  · have h₁ : Follows l p v.q (fun i => (Hilbert.tests (p i)).one) (Hilbert.tests v.q).one := by
      have := follows_expand (l := l) (p := p) (q := v.q) (S := ∅) (F := fun _ _ => 1) (G := fun _ => 1)
        fun _ => tendsto_const_nhds
      simpa only [Feedback.expand_one] using this
    have h₂ := h₁.inner hp h
    exact tendsto_nhds_unique h₂ (tendsto_const_nhds.congr' (hz.mono fun i hi => hi.symm))
  · refine tendsto_nhds_unique ((follows_word _ _).inner hp h) (((follows_word _ y).inner hp h).congr' ?_)
    filter_upwards [hw g] with i hi
    exact (hi n y).symm

end model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
