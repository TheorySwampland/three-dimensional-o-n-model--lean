module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer

/-! A summable family of layer budgets controls its full Hilbert
sum and every tail of that sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (h : ∀ S x, 0 < entries q S x) {k : ℕ} {d : ℝ}

def coefficients : Hilbert q →ₗ[ℝ] ∀ r, Word A r → ℝ where
  toFun := canon h
  map_add' x y := by
    funext r z
    change canon h (x + y) r z = canon h x r z + canon h y r z
    have hi : Carrier.inner h (x+y) r = Carrier.inner h x r + Carrier.inner h y r := by
      cases r with
      | zero => simp only [Carrier.inner,add_zero]
      | succ r => exact map_add _ _ _
    rw [canon,hi,add_sub_add_comm,map_add]
    rfl
  map_smul' c x := by
    funext r z
    change canon h (c • x) r z = c • canon h x r z
    have hi : Carrier.inner h (c • x) r = c • Carrier.inner h x r := by
      cases r with
      | zero => simp only [Carrier.inner,smul_zero]
      | succ r => exact map_smul _ _ _
    rw [canon,hi,← smul_sub,map_smul]
    rfl

theorem coeff_continuous (r : ℕ) (x : Word A r) :
    Continuous (fun V : Hilbert q => canon h V r x) := by
  have hi : Continuous (fun V => Carrier.inner h V r) := by
    cases r with
    | zero => exact continuous_const
    | succ r => exact ((Hilbert.sample q h).localize (box r)).continuous
  exact ((Hilbert.sample q h).average (box r) x).continuous.comp (continuous_id.sub hi)

theorem finite_decays {I : Type} (S : Finset I) {D : I → ℝ} {X : I → Hilbert q}
    (hk : 1 ≤ k) (hf : ∀ n ∈ S, Decays q k d (D n) (canon h (X n))) :
    Decays q k d (∑ n ∈ S, D n) (canon h (∑ n ∈ S, X n)) := by
  change Decays _ _ _ _ (coefficients h _)
  rw [map_sum]
  exact Decays.sum hf hk

variable {D : ℕ → ℝ} {X : ℕ → Hilbert q}

theorem series_summable (hk : 1 ≤ k) (hd : 0 < d) (hD : Summable D)
    (hf : ∀ n, Decays q (2*k) d (D n) (canon h (X n))) : Summable X :=
  Summable.of_norm_bounded hD fun n => norm_budget h hk hd (hf n)

theorem series_decays (hk : 1 ≤ k) (hd : 0 < d) (hD : Summable D)
    (hf : ∀ n, Decays q (2*k) d (D n) (canon h (X n))) :
    Decays q (2*k) d (∑' n, D n) (canon h (∑' n, X n)) := by
  have ht := (series_summable h hk hd hD hf).hasSum.tendsto_sum_nat
  have hu (m : ℕ) : Decays q (2*k) d (∑' n, D n) (canon h (∑ n ∈ range m, X n)) :=
    (finite_decays h (range m) (by omega) (fun n _ => hf n)).mono le_rfl le_rfl
      (hD.sum_le_tsum _ fun n _ => (hf n).nonneg)
  have hw : Words atTop (fun _ : ℕ => q) q := fun _ _ => tendsto_const_nhds
  exact decays_limit hw (fun _ => h) h (by omega) (.of_forall hu) fun r y =>
    ((coeff_continuous h r y).tendsto _).comp ht

theorem tail_decays (hk : 1 ≤ k) (hd : 0 < d) (hD : Summable D)
    (hf : ∀ n, Decays q (2*k) d (D n) (canon h (X n))) (m : ℕ) :
    Decays q (2*k) d (∑' n : ℕ, D (n+m)) (canon h ((∑' n, X n) - ∑ n ∈ range m, X n)) := by
  rw [← (series_summable h hk hd hD hf).sum_add_tsum_nat_add m,add_sub_cancel_left]
  exact series_decays h hk hd ((summable_nat_add_iff m).mpr hD) fun n => hf (n+m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
