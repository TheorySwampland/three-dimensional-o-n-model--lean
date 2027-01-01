module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Process
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Run

/-! Apply the covariance induction to the real field and the guarded correction at each level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed

open Network Network.Flow Acceleration Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Room Mass)
open UniqueCFT.Report (Law)
open Meet.Terminal (rule)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)
open Precision.Circuit (Source Safe corrected stage)
open Precision.Activity (size)
open scoped Topology

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J G ε : ℝ}
    {η : Wide} {m n : ℕ} {β : Group3 →* Equiv.Perm A}
    (s : Cluster.Scheme F u r H δ m n)
    (l : Length F u r δ) {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (pad : A) (cap : Experiment.Capacity hc J ε G)
    (q : ℝ) (base₀ : Source A F (r*(1/2+δ)) r H)
    (xs₀ : ℕ → Bundle.Pair F u r)
    (hv : Symmetry.Spatial.Strong β η U)
    (hp : ∀ k a, p.mass (β k a) = p.mass a)
    (hy : Selected β y) (ht : 0 ≤ t) (ht' : t < 1/2)
    (hr : Carrier.Spin.Central m (Gap.Local.border m t) (rule hc))
    (hk : Carrier.Tier.Respects β K)
    (hx : ∀ i, Affine.Background η q (xs₀ i))
    (h₀ : Affine.Uniform β η (Precision.Circuit.seed base₀))
    (hs : ∀ i, Safe l h m ε (Precision.Circuit.field s l y p pad cap q base₀ xs₀ i))

include hv hp hy ht ht' hr hk hx h₀ hs

theorem field : ∀ i, Affine.Uniform β η (Precision.Circuit.field s l y p pad cap q base₀ xs₀ i) := by
  let v := Precision.Circuit.field s l y p pad cap q base₀ xs₀
  refine process l s pad hv hp hy ht ht' hr hk v xs₀
    (fun j => corrected l y p (v j) cap) hx h₀ ?_ ?_
  · exact fun j => Precision.Circuit.guard_mass l y p (v j) cap (hs j)
  intro j
  unfold v
  rw [Precision.Circuit.field]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
