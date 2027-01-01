module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Bound

/-! Use the finite unmarked sum unchanged throughout the corrected positive induction. -/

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

variable {V W L D : ℝ}
local notation "dₛ" => stage g l y p pad cap q base xs E M₀ N
local notation "F₀" => Parent.fee F η r (zone m t) U a
local notation "C₀" => bound F η r K₁ (allowance l η A J) T a m

local notation "F₁" => Parent.ceiling F η r (zone m t) K₁ a

theorem restrict_transfer (hb : FiniteRows g η q base xs E M₀ N T Z)
    (hy : C = Parent.fraction l η * R) (hu : Activity.size U ≤ K₁)
    (hq : 1 ≤ q) {i : ℕ} (hi : i < N) (hs : Safe l h m ε (dₛ i)) (V : ℝ) :
    Transfer m H C₀ R F₁ q V ‖xs i‖ (E i) (E (i+1)) (dₛ i) (dₛ (i+1)) := by
  have hz : ∀ z, {z} ∉ E i → dₛ i {z} = 0 :=
    fun _ ho => stage_off g l y p pad cap q base xs i ho
  have ht' := step_transfer g l y p (dₛ i) pad (xs i) (M₀ i) _
    (guard_controlled l y p _ (M₀ i) cap hs) hy hq
    (finite_tracks g l y p pad cap q base xs hb hi.le) hz hu (hb.inside i hi) (le_refl _) V
  rw [stage_succ g l y p pad cap q base xs hi]
  constructor
  intro t ht hv he Y hY
  rw [trim_at hY]
  obtain ⟨a,b,ha,h₀,h₁,h₂⟩ := ht'.bound t ht hv he Y hY
  exact ⟨a,b,ha,h₀,fun hh => (h₁ hh).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Parent.fee_bound g.geometry.step hu) (norm_nonneg _))),h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
