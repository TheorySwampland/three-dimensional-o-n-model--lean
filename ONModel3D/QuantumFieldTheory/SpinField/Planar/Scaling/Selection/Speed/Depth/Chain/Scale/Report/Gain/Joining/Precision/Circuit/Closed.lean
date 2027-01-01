module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ball

/-! Pass all finite safety bounds and the sharp normalized decay to the same limiting process. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic.Report (zone)
open Cluster (Scheme)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open Recovery.Letter (Word)
open Parent (Entries Length)
open Turn
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q R Z K₁ T : ℝ}
    {η : Wide} {m a : ℕ} (g : Scheme F u r H δ m a) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (pad : A) (x : Bundle.Pair F u r)
    (M : Finset Site) (P : Site → Word A m → Law A) {S S' : Finset (Finset Site)}

open Precision.Count (Connected)
open Acceleration.Support (Space)
open Filter
open scoped Topology

variable {ι : Type} {f : Filter ι} {G ε : ℝ} (cap : Experiment.Capacity hc J ε G)
    {N : ℕ} {Y : Finset Site} {M₀ : ℕ → Finset Site} {E : ℕ → Finset (Finset Site)}

variable (q : ℝ) (base : Source A F (r*(1/2+δ)) r H)
    (xs : ℕ → Bundle.Pair F u r)
    (v : ℕ → Entries A F (r*(1/2+δ)) r)

variable {base' : ι → Source A F (r*(1/2+δ)) r H}
    {xs' : ι → ℕ → Bundle.Pair F u r} {n : ι → ℕ} {R₀ : ι → ℕ → Finset Site}

local notation "E₀" => (fun j i => Finset.filter (Connected H) (Finset.powerset (R₀ j i)))
local notation "M₁" => (fun j i => R₀ j (i+1))
local notation "d₁" => (fun j => stage g l y p pad cap q (base' j) (xs' j) (E₀ j) (M₁ j) (n j))
local notation "v₁" => field g l y p pad cap q base xs

set_option maxHeartbeats 800000 in
theorem closed [f.NeBot] {W R : ℝ}
    (hn : Tendsto n f atTop) (hr : ∀ i, Tendsto (fun j => R₀ j i) f atTop)
    (he : Continuous y.output)
    (hb : ∀ X hx, Tendsto (fun j => base' j X hx) f (𝓝 (base X hx)))
    (hx : ∀ i, Coordinates q f (fun j => xs' j i) (xs i))
    (hR : 0 < R) (hu : R ≤ 1) (hw : 0 ≤ W) (hε : l.up.cost η * W ≤ ε)
    (ha : ∀ j i, i ≤ n j → Fast.On q (E₀ j i) (d₁ j i) (W * R^i)) :
    (∀ j i, Safe l h m ε (d₁ j i)) ∧ (∀ i, Safe l h m ε (v₁ i)) ∧
    (∀ i, Activity.size (Parent.normalize l h ∘ Parent.cell (v₁ i) 0) ≤ ε * R^i) ∧
    ∀ i, Tendsto (fun j => d₁ j i) f (𝓝 (v₁ i)) := by
  have hd (j) (i) : Safe l h m ε (d₁ j i) :=
    stage_safe g l y p pad cap q (base' j) (xs' j) hR hu hw hε (ha j) i
  have hl := stage_limit g l y p pad cap q base xs hn hr he hb hx hd
  refine ⟨hd,fun i => safe_limit l _ (hl i) (Eventually.of_forall fun j => hd j i),?_,hl⟩
  intro i
  have hv : ∀ᶠ j in f, Fast.On q (E₀ j i) (d₁ j i) (W * R^i) :=
    (hn.eventually (eventually_ge_atTop i)).mono fun j hj => ha j i hj
  refine (normalized_limit l _ q (hl i) hv
    (labels_eventually (hr i) (Register.singleton_connected g.nonneg 0))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hε (pow_nonneg hR.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
