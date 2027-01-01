module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ceiling

/-! Pay the unmarked forcing with the remaining half-rate, uniformly across all finite depths. -/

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

theorem force_price {K P V₀ τ R L : ℝ} (hP : 0 ≤ P) (hR : 0 < R)
    (hL : 0 ≤ L) (hτ : 0 ≤ τ) {i : ℕ} (hv : V₀ ≤ K*τ*R^i) :
    L*V₀ ≤ R/2 * (Fast.charge P L K R * τ * R^i) := by
  have ha : L*K ≤ R/2 * Fast.charge P L K R := by
    linarith only [Fast.absorb (L := L) (K := K) hP hR]
  exact (mul_le_mul_of_nonneg_left hv hL).trans (by
    calc
      _ = L*K*(τ*R^i) := by ring
      _ ≤ R/2 * Fast.charge P L K R * (τ*R^i) :=
        mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by ring)

theorem charge_near {P L K R ε q : ℝ}
    (l : Length F u r δ) (η : Wide)
    (hq : 1 ≤ q) (hε : 0 < ε) :
    ∀ᶠ τ : ℝ in 𝓝 0, Fast.charge P L K R * ‖τ‖ ≤ (q^6)⁻¹ ∧
      l.up.cost η * (Fast.charge P L K R * ‖τ‖) ≤ ε := by
  have ht : Tendsto (fun τ : ℝ => Fast.charge P L K R * ‖τ‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0:ℝ)).const_mul (Fast.charge P L K R)
  have he : Tendsto (fun τ : ℝ => l.up.cost η * (Fast.charge P L K R * ‖τ‖)) (𝓝 0) (𝓝 0) := by
    simpa using ht.const_mul (l.up.cost η)
  exact (ht.eventually_le_const (Fast.small_rate hq)).and (he.eventually_le_const hε)

theorem charged {P₁ K τ : ℝ}
    (hb : FiniteRows g η q base xs E M₀ N T (P₁*‖τ‖))
    (hy : C = Parent.fraction l η * R) (hu : Activity.size U ≤ K₁)
    (hc' : Cluster.Budget (Register.constant m H) C₀ (R/4) q)
    (hP : 0 ≤ P₁) (hK : 0 ≤ K) (hR : 0 < R) (hr : R ≤ 1)
    (hn : Fast.charge P₁ F₁ K R * ‖τ‖ ≤ (q^6)⁻¹)
    (hs : l.up.cost η * (Fast.charge P₁ F₁ K R * ‖τ‖) ≤ ε)
    (ht : ∀ i < N, ‖xs i‖ ≤ K*‖τ‖*R^i) {i : ℕ} (hi : i ≤ N) :
    Fast.On q (E i) (dₛ i) (Fast.charge P₁ F₁ K R * ‖τ‖ * R^i) := by
  have hf : 0 ≤ F₁ := zero_le_one.trans (Parent.ceiling_one ..)
  exact restrict_on g l y p pad cap q base xs hb hy hu hc'
    (mul_le_mul_of_nonneg_right (Fast.below hf hK hR) (norm_nonneg τ))
    (mul_nonneg (Fast.charge_nonneg hP hf hK hR) (norm_nonneg τ))
    hR hr hn hs (fun j hj => force_price hP hR hf (norm_nonneg τ) (ht j hj)) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
