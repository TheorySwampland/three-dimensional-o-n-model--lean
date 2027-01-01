module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Algebra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.PeriodData

@[expose] public section
noncomputable section

/-! Read every integer layer on every test and basis vector from
one bounded measurable table. Undo its stronger discount before
passing to the operator of corrections. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open scoped Topology Ring

variable {T : Type*} [MeasurableSpace T] {r : ℕ} {τ θ : ℝ}

abbrev Layers (T : Type*) [MeasurableSpace T] (r : ℕ) :=
  Table.Map (ℤ × (T × Fin r))

def phaseEntry (T : Type*) [MeasurableSpace T] (r : ℕ) (τ : ℝ) (n : ℤ) :
    Layers T r →L[ℝ] (Fin r → ℝ) →L[ℝ] Table.Map T :=
  ∑ i, (StrongDual.smulRightL ℝ (Fin r → ℝ) (Table.Map T)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i)).comp
      (Flow.pullback (fun t => (n,t,i)) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
        (fun _ => τ^n.natAbs) measurable_const (abs_nonneg _) fun _ => le_rfl)

theorem phaseEntry_apply (τ : ℝ) (n : ℤ) (y : Layers T r) (g : Fin r → ℝ) (t : T) :
    phaseEntry T r τ n y g t = ∑ i, g i * (τ ^ n.natAbs * y (n,t,i)) := by
  rw [phaseEntry,_root_.sum_apply,_root_.sum_apply]
  exact map_sum (Table.eval t) _ _

theorem phaseEntry_single (τ : ℝ) (n : ℤ) (y : Layers T r) (i : Fin r) (t : T) :
    phaseEntry T r τ n y (Pi.single i 1) t = τ ^ n.natAbs * y (n,t,i) := by
  rw [phaseEntry_apply]
  simp [Pi.single_apply]

theorem phaseEntry_bound (T : Type*) [MeasurableSpace T] (r : ℕ) (ht : 0 ≤ τ) (n : ℤ) :
    ‖phaseEntry T r τ n‖ ≤ r * τ ^ n.natAbs := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun y g => ?_
  refine (Table.norm_le (by positivity)).mpr fun t => ?_
  rw [phaseEntry_apply]
  calc
    _ ≤ ∑ _ : Fin r, ‖g‖ * (τ ^ n.natAbs * ‖y‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg ht _)]
      exact mul_le_mul (norm_le_pi_norm g i)
        (mul_le_mul_of_nonneg_left (Table.norm_eval_le y _) (pow_nonneg ht _))
        (by positivity) (norm_nonneg g)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem weighted_slices (T : Type*) [MeasurableSpace T] (r : ℕ)
    (ht : 0 ≤ τ) (htθ : τ < θ) : PaidLayers θ (phaseEntry T r τ) :=
  layers_of_decay ht htθ (phaseEntry_bound T r ht)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Only the uncorrected real basis sums have to be checked on
the measurable table. They determine a unique vector response. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open scoped Topology Ring

variable {T : Type*} [MeasurableSpace T] {r : ℕ} {τ θ : ℝ}

theorem single_row {I : Type*} {a : I → (Fin r → ℝ) →L[ℝ] ℝ} {b : (Fin r → ℝ) →L[ℝ] ℝ}
    (h : ∀ j, HasSum (fun n => a n (Pi.single j 1)) (b (Pi.single j 1))) :
    HasSum a b := by
  have hf := hasSum_sum (s := Finset.univ) fun j _ => (h j).smul_const
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j)
  have hdec : (instDecidableEqFin r : DecidableEq (Fin r)) =
      fun i j => Classical.propDecidable (i = j) := Subsingleton.elim _ _
  have hr (L : (Fin r → ℝ) →L[ℝ] ℝ) :
      (∑ i, L (Pi.single i 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i) = L := by
    rw [hdec]
    exact Flow.Cut.row_expansion L
  rw [← hr b]
  apply hf.congr_fun
  intro i
  exact (hr (a i)).symm

variable {L : Table.Map T →L[ℝ] Table.Map T}
    {o : Table.Map T} {Z : Table.Map T → Layers T r}
    {B : Table.Map T → (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)}
    {A : Table.Map T → (Fin r → ℝ) →L[ℝ] Table.Map T}

theorem integerRows (ht : 0 ≤ τ) (htθ : τ < θ) (hθ : θ < 1)
    (hZ : AnalyticAt ℝ Z o) (hB : AnalyticAt ℝ B o) (h₀ : B o = 0)
    (ha : ∀ᶠ v in 𝓝 o, ∀ t j,
      HasSum (fun n : ℤ => L (phaseEntry T r τ n (Z v) (Pi.single j 1)) t)
        (A v (Pi.single j 1) t)) :
    PeriodRows θ o L Table.eval B A (fun v => total_field θ L (phaseEntry T r τ) (Z v) (B v) (A v))
      (fun v => collect θ (phaseEntry T r τ) (Z v)) := by
  refine (weighted_slices T r ht htθ).rows ⟨ht.trans_lt htθ,hθ⟩
    (fun _ _ h => Table.ext h) hZ hB h₀ ?_
  filter_upwards [ha] with v hv t
  exact single_row (hv t)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! The reference insertion on a stronger table can be measured
on any weaker width. All diagrams in the formula are evaluated
in the former coordinates. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open Network.Flow (Wide load load_pos value)
open scoped Topology Ring

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V}
    {α β γ : Wide} {τ θ : ℝ} {Z : Table.Map F.Tone → Layers F.Tone r}

theorem applied_form (s : F.Solvable ι N r o V) (hα : α.val ≤ β.val) (hβ : β.val < γ.val) :
    ∀ᶠ x in 𝓝 (F.slice o α.width), ∀ (t : F.Tone) (i : Fin r),
      load F.ratio.val F.cost γ.val t.val.val *
        s.flow β.val γ.val (F.widen α.val β.val x) (Pi.single i 1) t =
      s.response.form (value F.cost F.period_pos (F.put o α.width x) α.width) (t.val.val,i) := by
  have ht : Tendsto (F.widen α.val β.val) (𝓝 (F.slice o α.width)) (𝓝 (F.slice o β.width)) :=
    (F.slice_widen s.steady α β hα) ▸ (F.widen α.val β.val).continuous.tendsto _
  have hp : Tendsto (F.put o β.width) (𝓝 (F.slice o β.width)) (𝓝 o) := by
    have hc : Continuous (F.put o β.width) :=
      continuous_const.add ((F.inject β.width).continuous.comp (continuous_id.sub continuous_const))
    simpa only [F.put_slice] using hc.tendsto (F.slice o β.width)
  filter_upwards [ht.eventually (hp.eventually s.response.eval)] with x hx t i
  rw [s.flow_form β hβ _ _ t hx,F.value_put s.steady α β hα]
  simp [Pi.single_apply]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem load_phase (hβ : β.val < γ.val) (τ : ℝ) (n : ℤ) (y : Layers F.Tone r)
    (i : Fin r) (t : F.Tone) :
    load F.ratio.val F.cost γ.val t.val.val *
      F.widen β.val γ.val (phaseEntry F.Tone r τ n y (Pi.single i 1)) t =
      load F.ratio.val F.cost β.val t.val.val * (τ ^ n.natAbs * y (n,t,i)) := by
  rw [Flow.Frame.widen,Table.relax_apply_of_le _ _ _ hβ.le,← mul_assoc,F.load_tone,
    phaseEntry_single]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Allocate the scalar response among signed periods at a
strictly stronger width. Only one normalized analytic table
needs to be constructed for a frame. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open Network.Flow (Wide load load_pos value)
open scoped Topology Ring

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V}
    {α β γ : Wide} {τ θ : ℝ} {Z : Table.Map F.Tone → Layers F.Tone r}

structure PeriodLayers (s : F.Solvable ι N r o V) (α β : Wide) (τ : ℝ)
    (Z : Table.Map F.Tone → Layers F.Tone r) : Prop where
  interval : τ ∈ Set.Ioo (0:ℝ) 1
  room : α.val < β.val
  analytic : AnalyticAt ℝ Z (F.slice o α.width)
  sum : ∀ᶠ x in 𝓝 (F.slice o α.width), ∀ (t : F.Tone) (i : Fin r),
    HasSum (fun n : ℤ => load F.ratio.val F.cost β.val t.val.val *
      (τ ^ n.natAbs * Z x (n,t,i)))
      (s.response.form (value F.cost F.period_pos (F.put o α.width x) α.width) (t.val.val,i))

theorem PeriodLayers.wide_sum (h : PeriodLayers s α β τ Z) (hβ : β.val < γ.val) :
    ∀ᶠ x in 𝓝 (F.slice o α.width), ∀ (t : F.Tone) (i : Fin r),
      HasSum (fun n : ℤ => F.widen β.val γ.val (phaseEntry F.Tone r τ n (Z x) (Pi.single i 1)) t)
        (s.flow β.val γ.val (F.widen α.val β.val x) (Pi.single i 1) t) := by
  filter_upwards [h.sum,applied_form s h.room.le hβ] with x hx ha t i
  have hp := (load_pos F.ratio.property F.cost_pos γ.val t.val.val).ne'
  have hs := (hx t i).mul_left (load F.ratio.val F.cost γ.val t.val.val)⁻¹
  rw [← ha t i,inv_mul_cancel_left₀ hp] at hs
  refine hs.congr_fun fun n => ?_
  rw [← load_phase hβ,inv_mul_cancel_left₀ hp]

theorem PeriodLayers.physical_rows (h : PeriodLayers s α β τ Z)
    (data : s.PeriodData) (hβ : β.val < γ.val) (ht : τ < θ) (hθ : θ < 1) :
    let E := F.widen α.val β.val
    let L := F.widen β.val γ.val
    let B := (s.equationAt β).period ∘ E
    let A := s.flow β.val γ.val ∘ E
    PeriodRows θ (F.slice o α.width) L Table.eval B A
      (fun v => total_field θ L (phaseEntry F.Tone r τ) (Z v) (B v) (A v))
      (fun v => collect θ (phaseEntry F.Tone r τ) (Z v)) := by
  intro E L B A
  have he : E (F.slice o α.width) = F.slice o β.width := F.slice_widen s.steady α β h.room.le
  have hb : AnalyticAt ℝ B (F.slice o α.width) :=
    (s.equationAt β).period_analytic.comp_of_eq (E.analyticAt _) he
  have h₀ : B (F.slice o α.width) = 0 :=
    (congrArg (s.equationAt β).period he).trans (data.period_zero β)
  exact integerRows h.interval.1.le ht hθ h.analytic hb h₀ (h.wide_sum hβ)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
