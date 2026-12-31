module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Volume

/-! Interior kernels and exterior magnetic information in the same unweighted trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect
open Meet.Restart (Tight)
open Recovery.Smooth.Exterior

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {V : Finset Site} {f : Test A} {μ : FieldLaw 2} {U : Reader A}
    {T : ℕ → Tilt A} {P : ℕ → Sensor (Field 2) A}

theorem core_value (hu : Tight U) (hf : Reads V f) :
    ∃ r : ℕ, 1 ≤ r ∧ Measurable[information (core r)] (value U.sensor f) := by
  obtain ⟨r,hr⟩ := (StatisticalMechanics.eventually_subset_box V).exists
  refine ⟨r+1,by omega,value_local hu hf fun x hx => ?_⟩
  have h := Ball.cells_inner (I := (V : Set Site)) (coe_subset.mpr hr)
  rw [Nat.cast_add,Nat.cast_one,add_comm (r:ℝ) 1]
  exact (Metric.closedBall_subset_closedBall
    (by norm_num : (1:ℝ)/2 ≤ 1)).trans ((Set.subset_iUnion₂_of_subset x hx Set.Subset.rfl).trans h)

/-- The reading kernels on a fixed finite set agree eventually. Outside the deletion
box only exterior magnetic information is required. In particular the exterior law
may use a nonuniform grid in the far part of the trial. -/
structure Placement (μ : FieldLaw 2) (U : Reader A) (P : ℕ → Sensor (Field 2) A)
    (T : ℕ → Tilt A) : Prop where
  base : ∀ m, (T m).base = (P m).draw μ
  near : ∀ V : Finset Site, ∀ᶠ m in atTop, ∀ i ∈ V, ∀ ω, (P m).read ω i = U.sensor.read ω i
  far : ∀ L : ℕ, 16 ≤ L → ∀ᶠ n in atTop, ∀ i ∈ (T (L*(n+1))).zone, i ∉ window n →
    ∀ x, Measurable[information (Recovery.Smooth.Exterior.outside (radius n))]
      (fun ω => ((P (L*(n+1))).read ω i).mass x)

omit [Nonempty A] in
theorem uniform (hu : Tight U) (hb : ∀ m, (T m).base = U.sensor.draw μ) :
    Placement μ U (fun _ => U.sensor) T := by
  refine ⟨hb,fun _ => .of_forall fun _ _ _ _ => rfl,?_⟩
  intro L _
  refine .of_forall fun n i _ hi x => (hu.read i x).mono (information_mono ?_) le_rfl
  have he : (↑({i} : Finset Site) : Set Site) ⊆ (box (radius n) : Set Site)ᶜ := by
    rw [coe_singleton,Set.singleton_subset_iff]
    exact hi
  exact (Metric.closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    ((Set.subset_iUnion₂_of_subset i (mem_singleton_self i) Set.Subset.rfl).trans
      (Ball.cells_outer he))

theorem Placement.pair (h : Placement μ U P T) (hf : Reads V f)
    {L : ℕ} (hL : 16 ≤ L) (S : ℕ → Finset Site) (hs : ∀ᶠ n in atTop, window n ⊆ S n)
    (k : ℕ) (x : Site) :
    ∀ᶠ n in atTop, (T (L*(n+1))).removal.read (S n) k (f ∘ Reference.shift x) =
      pairing μ (value U.sensor f)
        (value (P (L*(n+1))) ((T (L*(n+1))).density (S n) k)) x := by
  have hm := (rate_top hL).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hm.eventually (h.near (StatisticalMechanics.move x V)),hs,
    window_contains (StatisticalMechanics.move x V)] with n hn he hv
  let m := L*(n+1)
  have hd : Disjoint (StatisticalMechanics.move x V) ((T m).zone \ S n) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (he (hv hi))
  change expect (T m).base ((f ∘ Reference.shift x) * (T m).density (S n) k) = _
  rw [h.base,signed_pair _ μ (hf.shift x).support ((T m).density_support _ _) hd,
    agree (P m) U.sensor (hf.shift x).support hn,pairing]
  exact integral_congr_ae (.of_forall fun ω => congrArg (· * _) (value_translate U hf x ω).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
