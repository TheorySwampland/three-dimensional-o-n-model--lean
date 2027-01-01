module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Stage

/-! Use the intersection of the actual domains of convergence for the four terms. The negative of the current center lies in that intersection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace RealArc

variable {G : Frame κ} {o : F.Tables} {g : G.Tables} {a₀ : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Local.Repricing F G c a₀ o g x y}

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}

variable {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}

open Network.Volume (Space)
open Precision.Seed (Bare)
open scoped NNReal

variable {b t : ℝ} {θ : Wide} {E : Set (Flow.Family × Space)}

namespace Stage

variable {M : Rates} (A : Stage e s hK hc v M t)
    (h : Ample G T K) (hs : Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val) (hE : MeasurableSet E)

open Start.Contact (Key drive raw)

def Admissible (e : Local.Repricing F G c a₀ o g x y) (s : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (z : ℝ) : Prop :=
  Scalar G a₀ (sample G g a₀ y z) c (raw F o a₀ x z) ∧
  ∀ (i : Key G d) n j, drive s.motor e v i z (n,j,i.2) =
    v z i.2 * (Start.Contact.coefficient s.motor (Start.Contact.move e.ends i.1)).form (raw F o a₀ x z) (n,j,i.2)

theorem admissible (e : Local.Repricing F G c a₀ o g x y) (s : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) :
    ∀ᶠ z in 𝓝 (0:ℝ), Admissible e s v z :=
  (sample_value e).and (Start.Contact.drive_form s.motor e v)

def Small (z : ℝ) : Prop :=
  (∀ i, ‖z‖ < (A.contact.radius i:ℝ)) ∧ ‖z‖ < (A.R:ℝ) ∧
    ‖z‖ < (A.S:ℝ) ∧ ‖z‖ < (A.U:ℝ)

theorem back : A.Small (-t) := by
  rw [Small,norm_neg]
  exact ⟨A.contact.small,A.drift_small,A.shell_small,A.bulk_small⟩

theorem small : ∀ᶠ z in 𝓝 (0:ℝ), A.Small z := by
  have h (r : ℝ) (hr : ‖t‖ < r) : ∀ᶠ z in 𝓝 (0:ℝ), ‖z‖ < r :=
    (continuous_norm.tendsto (0:ℝ)).eventually
      (gt_mem_nhds (by rw [norm_zero]; exact (norm_nonneg _).trans_lt hr))
  exact (eventually_all.mpr fun i => h _ (A.contact.small i)).and
    ((h _ A.drift_small).and ((h _ A.shell_small).and (h _ A.bulk_small)))

end Stage
end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
