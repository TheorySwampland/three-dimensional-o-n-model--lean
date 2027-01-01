module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Restricted

/-! A single ceiling for the unmarked terms gives the admissible ball throughout each restricted trial. -/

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

theorem restrict_on (hb : FiniteRows g η q base xs E M₀ N T Z)
    (hy : C = Parent.fraction l η * R) (hu : Activity.size U ≤ K₁)
    (hc' : Cluster.Budget (Register.constant m H) C₀ (R/4) q)
    (hz : Z ≤ W) (hw : 0 ≤ W) (hR : 0 < R) (hr : R ≤ 1)
    (hn : W ≤ (q^6)⁻¹) (hs : l.up.cost η * W ≤ ε)
    (ht : ∀ i < N, F₁*‖xs i‖ ≤ R/2*(W*R^i)) {i : ℕ} (hi : i ≤ N) :
    Fast.On q (E i) (dₛ i) (W*R^i) := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    exact (finite_on g q base xs hb (one_pos.trans_le hc'.one)).mono hz
  | succ i ih =>
    have he := mul_le_of_le_one_right hw (pow_le_one₀ hR.le hr (n := i))
    have hh := zero_le_one.trans (l.up.cost_one η)
    have hv : 0 ≤ W * R^i := by positivity
    have ha := ih (Nat.le_of_succ_le hi)
    have hf : 0 ≤ F₁ := zero_le_one.trans (Parent.ceiling_one ..)
    have hk : Safe l h m ε (dₛ i) := safe_of_on l _ ha hv
      (fun _ ho => stage_off g l y p pad cap q base xs i ho)
      ((mul_le_mul_of_nonneg_left he hh).trans hs)
    have htr := restrict_transfer g l y p pad cap q base xs hb hy hu hc'.one hi hk (W*R^i)
    exact (htr.next g.nonneg g.large hc' hf (norm_nonneg _) (he.trans hn) hv le_rfl ha).mono
      ((add_le_add le_rfl (ht i hi)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
