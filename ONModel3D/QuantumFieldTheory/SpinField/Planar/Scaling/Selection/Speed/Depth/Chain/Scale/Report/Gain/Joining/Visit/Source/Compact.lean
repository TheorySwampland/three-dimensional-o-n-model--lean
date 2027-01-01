module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Marked

/-! Bound all separated magnetic kernels in a single neighborhood of the stationary zero set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights KernelBound)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open Joint.Detect (tiny)
open QFTInfra.Foundation (Config)

theorem compact_datum (hz : Tendsto z l (𝓝 0)) {n : ℕ} (c : Fin n → Fin 2) (d : Spacing)
    {U : Set (Config 2 n)} (hU : IsCompact U) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ x ∈ U, |Mark.datum o η y.x (tiny (raw c x) d) (z i)| ≤ C := by
  have hh := y.analytic.continuousAt.tendsto.comp hz
  rw [y.anchored] at hh
  have hm := ((Slot.put_limit o η).comp hh).norm
  obtain ⟨C,hC⟩ := compact_load F η c d hU
  refine ⟨max 1 (‖o‖+1) * C,?_⟩
  filter_upwards [hm.eventually_le_const (lt_add_one ‖o‖)] with i hi x hx
  refine (value_le F _ η _).trans ?_
  exact mul_le_mul (max_le_max le_rfl hi) (hC x hx)
    (load_pos F.ratio.property F.cost_pos _ _).le (zero_le_one.trans (le_max_left ..))

theorem scaled_kernel (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto z l (𝓝 0))
    (hs : ∀ᶠ i in l, (fun j => g j (z i)) = 0) {n : ℕ} (c : Fin n → Fin 2)
    (d : Spacing) {U : Set (Config 2 n)}
    (hU : ∀ x ∈ U, Function.Injective x)
    (hd : ∀ x ∈ U, Legal F.protect F.ratio.val (tiny (raw c x) d).2 ∧
      F.Tuned (tiny (raw c x) d)) :
    ∀ᶠ i in l, ∀ x ∈ U,
      Mark.datum o η y.x (tiny (raw c x) d) (z i) =
        (d.val ^ y.exponent (z i))^n * y.kernel (z i) n c x := by
  filter_upwards [hz.eventually (y.ordinary hi hg),hs] with i he ht x hx
  rw [he ht _ (hd x hx).1 (hd x hx).2 (fun _ => rfl),standard]
  simp only [kernel,ite_eq_left (hU x hx)]
  change (∏ _j : Fin n, (d.val / (1:ℝ)) ^ y.exponent (z i)) *
    Mark.moment (y.lifted (z i)) (raw c x) = _
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_one]

theorem kernel_bound (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto z l (𝓝 0))
    (hs : ∀ᶠ i in l, (fun j => g j (z i)) = 0) :
    KernelBound l (y.kernel ∘ z) := by
  intro n c U hU hu
  obtain ⟨d,hd⟩ := common_unit F c hU hu
  obtain ⟨C,hC⟩ := y.compact_datum hz c d hU
  let f := fun δ : ℝ => (d.val ^ δ)^n
  have hf : Continuous f :=
    (continuous_const.rpow continuous_id (fun _ => Or.inl d.property.ne')).pow _
  have hp : ∀ δ, 0 < f δ := fun δ => pow_pos (Real.rpow_pos_of_pos d.property δ) _
  refine ⟨C / (f Δ/2),?_⟩
  filter_upwards [hC,y.scaled_kernel hi hg hz hs c d hu hd,
    ((hf.tendsto _).comp (y.exponent_limit hz)).eventually_const_le (half_lt_self (hp Δ))]
    with i hc he h x hx
  have hm := hc x hx
  rw [he x hx,abs_mul,abs_of_pos (hp _)] at hm
  rw [Real.norm_eq_abs,le_div_iff₀ (half_pos (hp Δ)),mul_comm]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
