module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Band.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Local

/-! The complete record in a finite window stores the fine report
and all angles. A release retains the report and the angles outside T. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

open StatisticalMechanics NonGaussian Carrier
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Construction.Mesh.Root
open Block (index region tile collar)
open Recovery.Letter (Word Sensor)
open Shield.Raw (Evidence Weight)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Λ T : Finset Site} {R L : ℕ} {P : Sensor A 0 L}

abbrev Tape (A : Type) (R : ℕ) (Λ : Finset Site) := Pattern 2 Λ × Word A R

def record (Λ : Finset Site) (q : Word A R × Ω) : Tape A R Λ :=
  (LayerBridge.Exterior.read Λ q.2,q.1)

def setup (y : Tape A R Λ) : Word A R × Ω :=
  (y.2,fillRegion Λ (Stress.Fixed.exterior 0) y.1)

def evidence (A : Type) (R L : ℕ) (Λ T : Finset Site) : Evidence (Word A R) where
  pins := Λ \ region 0 L T
  code := Eq
  equiv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem record_setup (x : Tape A R Λ) : record Λ (setup x) = x :=
  Prod.ext (Reflect.Trial.read_fill _ _ _) rfl

omit [Fintype A] [MeasurableSingletonClass A] in
theorem record_measurable (Λ : Finset Site) :
    Measurable (record (A := A) (R := R) Λ) :=
  ((continuous_read Λ).measurable.comp measurable_snd).prodMk measurable_fst

omit [Fintype A] [MeasurableSingletonClass A] in
theorem setup_measurable : Measurable (setup (A := A) (R := R) (Λ := Λ)) :=
  measurable_snd.prodMk ((continuous_fill _ _).measurable.comp measurable_fst)

def row (P : Sensor A 0 L) (Λ T : Finset Site) (q : Word A R × Ω) : Measure (Tape A R Λ) :=
  (resample P q.1 T q.2).toMeasure.map (fun τ => record Λ (q.1,τ))

instance row_prob (q : Word A R × Ω) : IsProbabilityMeasure (row P Λ T q) := by
  unfold row
  infer_instance

theorem row_measurable (P : Sensor A 0 L) (Λ T : Finset Site) :
    Measurable (row (R := R) P Λ T) := by
  refine measurable_from_prod_countable_right fun x => ?_
  exact (Measure.measurable_map _ ((record_measurable Λ).comp measurable_prodMk_left)).comp
    (Stress.Fixed.Construction.Posterior.measurable_conditioned_measure (P.code x)
      (P.measurable_code x) 0 (region 0 L T))

def update (P : Sensor A 0 L) (R : ℕ) (Λ T : Finset Site) : Kernel (Tape A R Λ) (Tape A R Λ) :=
  ⟨fun x => row P Λ T (setup x),(row_measurable P Λ T).comp setup_measurable⟩

instance update_markov : IsMarkovKernel (update P R Λ T) := ⟨fun _ => row_prob _⟩

theorem fixed (x : Tape A R Λ) :
    ∀ᵐ z ∂update P R Λ T x, (evidence A R L Λ T).same x z := by
  let q := setup x
  have he : record Λ q = x := record_setup x
  have hs : Measurable (fun τ => record Λ (q.1,τ)) :=
    (record_measurable _).comp measurable_prodMk_left
  have hm : MeasurableSet {z : Tape A R Λ | (evidence A R L Λ T).same x z} := by
    have heq : {z : Tape A R Λ | (evidence A R L Λ T).same x z} =
        {z | (∀ i : ↥Λ, i.val ∈ Λ \ region 0 L T → x.1 i = z.1 i) ∧ x.2 = z.2} := by
      ext z
      exact ⟨fun h => ⟨h.raw,h.atom⟩,fun h => ⟨h.1,h.2⟩⟩
    rw [heq]
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun measurable_const ((measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Tape A R Λ → Pattern 2 Λ)))).inter
        (measurableSet_eq_fun measurable_const measurable_snd)
  change ∀ᵐ z ∂(resample P q.1 T q.2).toMeasure.map (fun τ => record Λ (q.1,τ)),
    (evidence A R L Λ T).same x z
  rw [ae_map_iff hs.aemeasurable hm]
  filter_upwards [resample_fixed (P := P) (y := q.1) (V := T) (σ := q.2)] with τ hτ
  refine ⟨fun i hi => ?_,rfl⟩
  have hv : index 0 L i.val ∉ T := fun h => (Finset.mem_sdiff.mp hi).2 (Block.mem_region.mpr h)
  exact (congrFun (congrArg Prod.fst he.symm) i).trans (hτ i.val hv).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior
end
