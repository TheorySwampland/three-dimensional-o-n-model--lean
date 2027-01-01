module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Field

/-! Install the actual stage with the canonical homogeneous limit as its limiting process. -/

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
open Precision.Circuit (Source Safe corrected)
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


variable {M : ℕ}
    (base : ℕ → Source A F (r*(1/2+δ)) r H)
    (xs : ℕ → ℕ → Bundle.Pair F u r)
    (E : ℕ → ℕ → Finset (Finset Site)) (M₀ : ℕ → ℕ → Finset Site) (N : ℕ → ℕ)

local notation "d₁" => (fun j => Precision.Circuit.stage s l y p pad cap q (base j) (xs j) (E j) (M₀ j) (N j))
local notation "v₁" => Precision.Circuit.field s l y p pad cap q base₀ xs₀

def install (hd : ∀ j i, Safe l h m ε (d₁ j i))
    (hb : ∀ i, size (normalize l h ∘ cell (v₁ i) 0) ≤ ε * (((width m:ℝ)^M)⁻¹)^i)
    (hw : ∀ i, Tendsto (fun j => d₁ j i) atTop (𝓝 (v₁ i))) :
    Experiment.Installed cap y.edit p β M (atTop : Filter ℕ) :=
  Affine.install l hy cap hr hk hp d₁ v₁ (fun j i => hd j i) hb
    (field s l y p pad cap q base₀ xs₀ hv hp hy ht ht' hr hk hx h₀ hs) hw

theorem install_rules (hd : ∀ j i, Safe l h m ε (d₁ j i))
    (hb : ∀ i, size (normalize l h ∘ cell (v₁ i) 0) ≤ ε * (((width m:ℝ)^M)⁻¹)^i)
    (hw : ∀ i, Tendsto (fun j => d₁ j i) atTop (𝓝 (v₁ i))) (j i : ℕ) (z : Site) :
    (install s l y p pad cap q base₀ xs₀ hv hp hy ht ht' hr hk hx h₀ hs
      base xs E M₀ N hd hb hw).rules j i z = corrected l y p (d₁ j i) cap z := by
  exact (Precision.Circuit.guard_eq l y p (d₁ j i) cap (hd j i) z).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
