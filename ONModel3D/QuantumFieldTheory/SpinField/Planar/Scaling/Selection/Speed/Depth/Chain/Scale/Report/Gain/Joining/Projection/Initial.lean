module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Singleton

/-! Fix a single initial prediction. It is made on a block of
radius zero, since the microscopic letter already contains the
entire group of fine symbols. -/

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

open Tier (zeroMean)
open Feedback (summed)
open scoped RealInnerProductSpace

variable {F : ∀ r, Word A r → ℝ} {a : Bounds} [Nonempty B]

variable {K₀ : Word A 0 → Law U} {H₀ : Word A 0 → Law B}
    {s₀ : List (Stage (Word A 0 × U))} (h : Certified a hp hq H₀ K₀ b s₀)

def Certified.firstColumn (h : Certified a hp hq H₀ K₀ b s₀)
    (F : ∀ r, Word A r → ℝ) : Hilbert q :=
  Classical.choose (adjoint_exists h.reports h.fine h.coarse
    (blockSum h.fine 0 (summed p (zeroMean p F))))

def Certified.initial (h : Certified a hp hq H₀ K₀ b s₀)
    (F : ∀ r, Word A r → ℝ) : Hilbert q :=
  h.firstColumn F + forcing hp hq K₀ b s₀ a.j

omit [Nonempty A] [Nonempty B] [Nonempty U] in
theorem Certified.first_pair (F : ∀ r, Word A r → ℝ) :
    Adjoint H₀ (blockSum h.fine 0 (summed p (zeroMean p F))) (h.firstColumn F) :=
  (Classical.choose_spec (adjoint_exists h.reports h.fine h.coarse
    (blockSum h.fine 0 (summed p (zeroMean p F))))).1

omit [Nonempty U] [Nonempty A] [Nonempty B] in
theorem Certified.initial_zero (hd : 0 < d) (hf : Decays p 2 d D F) :
    (Hilbert.sample q hq).law (h.initial F) = 0 := by
  rw [Certified.initial,map_add,(h.first_pair F).mean hp hq,
    block_zero h.fine hp (zero_mean hp hd hf),forcing,mean_zero,add_zero]

theorem Certified.first_link {e : ℝ} (hd : 0 < d) (he : 0 < e)
    (hf : Decays p 2 d D F) (hv : Tier.Slim hq 2 e E (h.initial F)) :
    Trial.Linked (a.settings A U 0 s₀.length hd he (D+D) E)
      0 p (zeroMean p F) q (canon hq (h.initial F)) :=
  h.linked hd he (add_nonneg hf.nonneg hf.nonneg) (Tier.zeroMean_decays (by decide) hf)
    (h.first_pair F) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
