module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Certified

/-! The choice of the limiting source is independent of the order
of the moment estimate. All phases use its own output mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open History (Stage Disclosure origin)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine)
open Real (log)

variable {A B U : Type} {m s n N j k L L₀ : ℕ}
    [Fintype U] [Nonempty U] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ δ c C d D M ρ E : ℝ}
    {K : Word A m → Law U} {b : U → B} {l : List (Stage (Word A m × U))}
    {hp : ∀ S x, 0 < entries p S x}

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}

open Tile (experiment contain format)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)

variable {B₀ : Bounds}

def limitSource (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S y, 0 < entries q S y)
    (K : Word A m → Law U) (b : U → B) (l : List (Stage (Word A m × U))) (j : ℕ) : Hilbert q :=
  limUnder atTop (source hp hq K b l j)

def forcing (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S y, 0 < entries q S y)
    (K : Word A m → Law U) (b : U → B) (l : List (Stage (Word A m × U))) (j : ℕ) : Hilbert q :=
  fluctuation hq (limitSource hp hq K b l j)

local notation "Z₀" => limitSource hp hq K b l B₀.j
local notation "M₀" => forcing hp hq K b l B₀.j
local notation "E₀" => B₀.amount A U m l.length k

theorem Certified.limit (h : Certified B₀ hp hq H K b l) (hk : 2 ≤ k) :
    Tendsto (source hp hq K b l B₀.j) atTop (𝓝 Z₀) ∧
    Tier.Slim hq k (B₀.decay k) E₀ Z₀ ∧
    ∀ n : ℕ, NormLE q k (E₀ * exp (-(B₀.decay k*n))) (Z₀ - source hp hq K b l B₀.j n) := by
  obtain ⟨Z,hz,hs,ht⟩ := Projection.output h.fine h.coarse h.reports h.output
    (B₀.height_pos A U m l.length) (B₀.fee_nonneg A U m l.length)
    B₀.terminal B₀.shield (half_pos B₀.rate_pos) hk h.tails h.terminal
  unfold limitSource
  rw [hz.limUnder_eq]
  exact ⟨hz,hs,ht⟩

theorem Certified.centered (h : Certified B₀ hp hq H K b l) (hk : 2 ≤ k) :
    (Hilbert.sample q hq).law M₀ = 0 ∧
    Tier.Slim hq k (B₀.decay k) (2*E₀) M₀ ∧
    ∀ n : ℕ, NormLE q k (2*E₀ * exp (-(B₀.decay k*n)))
      (M₀ - fluctuation hq (source hp hq K b l B₀.j n)) := by
  obtain ⟨_,hs,ht⟩ := h.limit hk
  refine ⟨mean_zero _ _,centered_slim hk hs,fun n => ?_⟩
  rw [mul_assoc]
  exact centered_norm hq hk (ht n)

variable [Nonempty B] {F : ∀ k, Word A k → ℝ} {e : ℝ} {Y : Hilbert q}

theorem Certified.linked (h : Certified B₀ hp hq H K b l) (hd : 0 < d) (he : 0 < e)
    (hD : 0 ≤ D) (hf : Decays p 2 d D F)
    (hy : Adjoint H (blockSum h.fine m (summed p F)) Y)
    (hW : Tier.Slim hq 2 e E (Y + M₀)) :
    Trial.Linked (B₀.settings A U m l.length hd he D E) m p F q (canon hq (Y + M₀)) :=
  Projection.linked h.fine h.coarse h.disclosure h.reports h.output B₀.letter h.lower
    B₀.kernel h.privateFloor hd (half_pos B₀.rate_pos) he B₀.rate_pos hD
    (B₀.fee_nonneg A U m l.length) hf h.tails (h.limit (k := 2) le_rfl).1 hy hW
    (fun L R hR _ hL => h.guards L R hR hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
