module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Magnetic.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Geometry.Zone

/-! Read the two finite magnetic records on the exact mesh.
The label comparison only tests indicators of a pair of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open Turn (center level)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι}

def letter (h : Realizes ν S p u Q) (b : ℕ → Recovery.Cut) (m n : ℕ) (σ : Patch.Spin) :=
  read b m (Window.normalized h n σ)

theorem letter_measurable (h : Realizes ν S p u Q) (hS : IsRawField S)
    (b : ℕ → Recovery.Cut) (m n : ℕ) : Measurable (letter h b m n) :=
  Recovery.Block.Distance.measurable hS (probeUnit ν S p) (Window.mesh h) b m n

theorem letter_on (h : Realizes ν S p u Q) (hS : IsRawField S) (hb : Generates D Q b)
    (m : ℕ) : ∀ᶠ n in atTop, DependsOn (letter h b m n) (Collar.table h D n) := by
  have hc : Contains D (Window.mesh h) (Collar.table h D) :=
    fun _ hf => .of_forall fun _ => Set.preimage_mono hf.2
  filter_upwards [Recovery.Block.Prediction.available hS (probeUnit ν S p) hb hc m] with n hn
  exact Recovery.Cell.depends_read _ _ hn

def key (h : Realizes ν S p u Q) (b c : ℕ → Recovery.Cut) (m k n : ℕ) (σ : Patch.Spin) :=
  (letter h b m n σ,letter h c k n σ)

theorem key_measurable (h : Realizes ν S p u Q) (hS : IsRawField S)
    (b c : ℕ → Recovery.Cut) (m k n : ℕ) : Measurable (key h b c m k n) :=
  (letter_measurable h hS b m n).prodMk (letter_measurable h hS c k n)

def Accepts (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t w s : ℝ)
    (P : ι → Pair) : Prop :=
  ∀ a > (0:ℝ), ∀ D E : Set (Point 2), IsOpen D → IsOpen E →
    D ⊆ Region.zone t w a true → E ⊆ Region.zone t w a false →
    ∀ b c : ℕ → Recovery.Cut, Generates D Q b → Generates E Q c →
    ∀ (m k : ℕ) (v : Row m × Row k),
      Margin.Passes h l j (Turn.face h t w s ∘ j) P (Margin.flag (key h b c m k ∘ j) v)

theorem accepts_of_products (hS : IsRawField S) (hj : Tendsto j l atTop)
    (ht : ∀ a > (0:ℝ), ∀ X Y : ι → Reading, (∀ i, Valid (X i)) → (∀ i, Valid (Y i)) →
      (∀ᶠ i in l, DependsOn (X i) (Collar.table h (Region.zone t w a true) (j i))) →
      (∀ᶠ i in l, DependsOn (Y i) (Collar.table h (Region.zone t w a false) (j i))) →
      Margin.Passes h l j (Turn.face h t w s ∘ j) P (fun i σ => X i σ * Y i σ)) :
    Accepts h l j t w s P := by
  intro a ha D E _ _ hD hE b c hb hc m k v
  let x i := Margin.flag (letter h b m ∘ j) v.1 i
  let y i := Margin.flag (letter h c k ∘ j) v.2 i
  have hv (b : ℕ → Recovery.Cut) (m : ℕ) (z : Row m) (i : ι) :
      Valid (Margin.flag (letter h b m ∘ j) z i) := by
    refine ⟨Measurable.ite ((letter_measurable h hS b m (j i)) (measurableSet_singleton z))
      measurable_const measurable_const,fun σ => ?_⟩
    unfold Margin.flag
    split <;> simp
  have he : Margin.flag (key h b c m k ∘ j) v = fun i σ => x i σ * y i σ := by
    funext i σ
    by_cases h₁ : letter h b m (j i) σ = v.1 <;>
      by_cases h₂ : letter h c k (j i) σ = v.2 <;>
        simp [Margin.flag,key,x,y,h₁,h₂,Prod.ext_iff]
  rw [he]
  refine ht a ha x y (hv b m _) (hv c k _) ?_ ?_
  · filter_upwards [hj.eventually (letter_on h hS hb m)] with i hi
    have he : DependsOn (letter h b m (j i)) (Collar.table h (Region.zone t w a true) (j i)) :=
      hi.mono (Set.preimage_mono hD)
    intro σ τ e
    exact congrArg (fun z => Margin.flag (fun _ : Unit => fun _ => z) v.1 () σ) (he e)
  filter_upwards [hj.eventually (letter_on h hS hc k)] with i hi
  have he : DependsOn (letter h c k (j i)) (Collar.table h (Region.zone t w a false) (j i)) :=
    hi.mono (Set.preimage_mono hE)
  intro σ τ e
  exact congrArg (fun z => Margin.flag (fun _ : Unit => fun _ => z) v.2 () σ) (he e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
