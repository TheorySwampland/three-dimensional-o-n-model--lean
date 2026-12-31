module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Band.Prediction

/-! A single short posterior for each local mask. Its predictions
are unchanged when the unseen letters and angles are blanked. -/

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
open Reflect.Trial (key)
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {A : Type} {Λ T : Finset Site} {R L t : ℕ} {i : Site}

def target (L : ℕ) (i : Site) (z : Tape A R Λ) : Pattern 2 (tile 0 L i) :=
  LayerBridge.Exterior.read (tile 0 L i) (setup z).2

theorem target_reads {f : Ω → ℝ} (hf : DependsOn f (tile 0 L i : Set Site)) :
    Shield.Frontier.Reads (target (A := A) (R := R) (Λ := Λ) L i)
      (fun z => f (setup z).2) :=
  fun _ _ h => hf fun j hj => congrFun h ⟨j,hj⟩

theorem recovered (hi : tile 0 L i ⊆ Λ) {f : Ω → ℝ} (hf : DependsOn f (tile 0 L i : Set Site))
    (q : Word A R × Ω) : f (setup (record Λ q)).2 = f q.2 :=
  hf fun j hj => congrFun (congrArg Prod.fst (record_setup (record Λ q))) ⟨j,hi hj⟩

variable [Nonempty A]

def short (A : Type) [Nonempty A] (R L t : ℕ) (i : Site) (S : Finset Site) :
    Evidence (Word A R) where
  pins := region 0 L (Trace.window t i \ S)
  code := fun x y => ∀ j ∈ Trace.window t i, Carrier.extend x j = Carrier.extend y j
  equiv := ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,
    fun h g j hj => (h j hj).trans (g j hj)⟩

theorem short_same (q : Word A R × Ω) :
    (short A R L t i (T ∩ Trace.window t i)).same
      (record Λ q) (record Λ (key L t T i q)) := by
  constructor
  · intro j hj
    have hv := Finset.mem_sdiff.mp (Block.mem_region.mp hj)
    have hp : index 0 L j.val ∈ StatisticalMechanics.move i (box t) \ T :=
      Finset.mem_sdiff.mpr ⟨hv.1,fun h => hv.2 (Finset.mem_inter.mpr ⟨h,hv.1⟩)⟩
    change q.2 j.val = (key L t T i q).2 j.val
    simp only [key,ite_eq_left hp]
  intro j hj
  change Carrier.extend q.1 j = Carrier.extend (key L t T i q).1 j
  change j ∈ StatisticalMechanics.move i (box t) at hj
  by_cases h : j ∈ box R
  · simp only [Carrier.extend,dite_eq_left h,key,ite_eq_left hj]
  simp only [Carrier.extend,dite_eq_right h]

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (w : Weight Λ (Word A R))

def prediction (L t : ℕ) (i : Site) (S : Finset Site) (q : Word A R × Ω) (f : Ω → ℝ) : ℝ :=
  ∫ z, f (setup z).2 ∂w.posterior (short A R L t i S) (record Λ q)

theorem prediction_key (q : Word A R × Ω) (f : Ω → ℝ) :
    prediction w L t i (T ∩ Trace.window t i) (key L t T i q) f =
    prediction w L t i (T ∩ Trace.window t i) q f := by
  unfold prediction
  rw [← w.same _ (short_same q)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior
end
