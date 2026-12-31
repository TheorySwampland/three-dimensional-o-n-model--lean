module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Raw
import UniqueCFT.Lattice.Report.Energy

/-! Read both parts of the score in the very same private experiment.
The first uses the complete fine marginal, the second the translated
prefix law on one smaller box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open UniqueCFT.Report (Law)
open History (Stage Disclosure)
open Draw (Cell Tape)
open Tile (Sample record experiment format joint θ)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open scoped RealInnerProductSpace

variable {A B U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] {p : Letters A} {m R R' : ℕ} {i : Cell R}
    {a c d C D M κ δ T : ℝ} {L₀ : ℕ}

variable (h : combine (8*R) m ≤ 8*R') (hp : ∀ S x, 0 < entries p S x)
    (K : Word A m → Law U) (b : U → B) (l : List (Stage (Word A m × U)))
    (F : ∀ k, Word A k → ℝ) (j L L' : ℕ)

local notation "J₀" => joint h hp K b (θ j R) l (Tile.phase j R l.length) F j L L'
local notation "T₀" => format h l b K (Tile.phase j R l.length)

theorem averaged_read {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    (Q : Law Ω) (ν : Law Θ) (f X G : Ω → ℝ) (W V : Θ → Ω → ℝ)
    (hw : ∀ t x, W t x = X x + V t x)
    (hv : ∀ x, ν.mean (fun t => V t x) = G x) :
    ν.mean (fun t => Q.mean (fun x => f x * W t x)) =
      Q.mean (fun x => f x * X x) + Q.mean (fun x => f x * G x) := by
  rw [ν.mean_comm Q (fun t x => f x * W t x),← Q.mean_add]
  refine congrArg Q.mean (funext fun x => ?_)
  simp_rw [hw]
  rw [ν.mean_const_mul,ν.mean_add,ν.mean_const,hv,mul_add]

theorem split_read (hh : Homogeneous p) (hl : Disclosure (b ∘ Prod.snd) l)
    (hL : L ≤ 8*R) (hw : Trace.window L i.val ⊆ box (8*R)) (f : Word B (8*R) → ℝ) :
    (J₀).θ.mean (fun t => (J₀).Q.mean (fun x => f ((J₀).Y x) * (J₀).A t i.val x)) =
      (∑ z ∈ box m, dot h hp K b f F (3*L') (Tape.point m i.val z)) +
        (historyLaw hp K (8*R)).mean (fun x =>
          f (lastWord b x) * charge hp K l j L (crop hw x)) := by
  let G (x : Sample A U (8*R') (8*R)) := charge hp K l j L (crop hw (record h x).1)
  have he := averaged_read (J₀).Q (J₀).θ (fun x => f ((J₀).Y x)) (Tape.block J₀ m F L' i.val)
    G (fun t => (J₀).A t i.val) (fun t => (T₀).fee J₀ j L t i)
    (fun t => Tile.read h hp K b (θ j R) l (Tile.phase j R l.length) F j L L' t i)
    (local_average h hp K b l F j L L' hh hl hL hw)
  refine he.trans (congrArg₂ (· + ·) ?_ ?_)
  · simp only [Tape.block,mul_sum]
    exact (J₀).Q.mean_sum (box m) (fun z x =>
      f ((J₀).Y x) * Reflect.partialField F (3*L')
        (Reference.shift (Tape.point m i.val z) (Carrier.extend ((J₀).X x))))
  exact (Tile.both h hp K).mean (fun x => f (lastWord b x) * charge hp K l j L (crop hw x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
