module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Class
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Limit

/-! A centered cubic template gives a centered cubic letter vector.
The conclusion passes to the limit of the moving word laws. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Critical NonGaussian Reference
open Selection.Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Contact (Words Follows model_positive)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {p : Letters A}
    {U : Sensor Ω A} {Y : Hilbert p} {X : Ω → ℝ}

theorem spread_even (hν : IsFreeBoundaryState betaChi ν) (h : X ∈ Even ν)
    {t : ℕ} (ht : 0 < t) (m : ℕ) : spread (grid t m) X ∈ Even ν := by
  have hY := Even.gather hν h t m
  rw [show spread (grid t m) X = fun σ => ((box m).card:ℝ)⁻¹*gather t m X σ from
    funext (spread_grid ht X)]
  refine ⟨⟨fun g σ => ?_,?_⟩,continuous_const.mul hY.2⟩
  · dsimp only
    rw [hY.1.1]
  rw [integral_const_mul,hY.1.2,mul_zero]

theorem weight_identity (h : Reads U ν Y X fun _ _ => 0) (S : Finset Site) (x : ↥S → A) :
    ⟪(Hilbert.tests p).word S x,Y⟫ = ∫ σ, X σ * prob U S x σ ∂ν.toMeasure := by
  rw [h S x]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  unfold score Spin.mark
  split_ifs <;> simp

theorem centered_word (h : Reads U ν Y X fun _ _ => 0) (hX : X ∈ Even ν) :
    ⟪(Hilbert.tests p).one,Y⟫ = 0 := by
  rw [← Feedback.expand_one p ∅,Selection.Meet.Reading.Tests.expand,sum_inner]
  refine sum_eq_zero fun x _ => ?_
  rw [real_inner_smul_left,one_mul,weight_identity h]
  have he (σ : Ω) : prob U ∅ x σ = 1 := Fintype.prod_empty _
  simp_rw [he,mul_one]
  exact hX.1.2

variable [Nonempty A] {Q : FieldLaw 2} {m : ℕ} {Δ : ℝ} (v : Model Q Δ m A)

theorem turned_word (hν : IsFreeBoundaryState betaChi ν) (h : Reads U ν Y X fun _ _ => 0)
    (hX : X ∈ Even ν) (hu : Covariant v.U.letter U) (g : Group3)
    (n : ℕ) (y : Recovery.Letter.Word A n) :
    ⟪(Hilbert.tests p).word (box n) (v.U.pattern g n y),Y⟫ =
      ⟪(Hilbert.tests p).word (box n) y,Y⟫ := by
  rw [weight_identity h,weight_identity h]
  have ht := Spin.turn_law hν g
  have h₁ := integral_map ht.measurable.aemeasurable
    ((hX.2.measurable.mul (prob_measurable U (box n) y)).aestronglyMeasurable (μ := ν.toMeasure.map (turn g)))
  rw [ht.map_eq] at h₁
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h₁.symm
  change X σ * prob U _ _ σ = X (turn g σ) * prob U _ y (turn g σ)
  rw [hX.1.1]
  refine congrArg (X σ * ·) (Fintype.prod_equiv (v.U.index g n) _ _ fun i => ?_)
  have h₂ := hu g σ i.val ((v.U.letter g).symm (y (v.U.index g n i)))
  rw [Equiv.apply_symm_apply,← v.sites g] at h₂
  exact h₂.symm

theorem limit_symmetric (hν : IsFreeBoundaryState betaChi ν)
    {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → Letters A}
    {V : ∀ i, Hilbert (p i)} {W : Hilbert v.q}
    (h₀ : ∀ i S x, 0 < entries (p i) S x) (hp : Words l p v.q) (hv : Follows l p v.q V W)
    (hB : ∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D : ℝ,
      ∀ᶠ i in l, Decays (p i) (2*k) d D (canon (h₀ i) (V i)))
    (hr : ∀ᶠ i in l, ∃ (U : Sensor Ω A) (X : Ω → ℝ),
      Reads U ν (V i) X (fun _ _ => 0) ∧ X ∈ Even ν ∧ Covariant v.U.letter U) :
    W ∈ symmetricSubspace v := by
  choose! d hd D hD using hB
  have hw : W ∈ LocalTest.regular v.fixed :=
    Contact.regular_budget v (d := d) (D := D) fun k hk =>
      ⟨hd k hk,Contact.canon_limit h₀ (model_positive v) hp hv (by omega) (hD k hk)⟩
  refine ⟨⟨W,hw⟩,Contact.follows_symmetric v (x := ⟨W,hw⟩) hp hv ?_ ?_,rfl⟩
  · intro g
    filter_upwards [hr] with i hi
    obtain ⟨U,X,h,hX,hU⟩ := hi
    exact turned_word v hν h hX hU g
  filter_upwards [hr] with i hi
  obtain ⟨U,X,h,hX,_⟩ := hi
  exact centered_word h hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
