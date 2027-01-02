module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Apply the measured covariance bound on a moving physical panel, uniformly in both admissible cutoffs. At every interior sampling point the measured neighboring covariance agrees to any fixed exponent below the truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open WordJet PowerSeries
open Actual.Ancestor
open Actual.Reverse (Test)
open Actual.Overlap

variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {n k : ℕ} {x : ℕ → X} {ξ : X} {a u b : ℕ}

open Actual.Overlap.Neighbor (index panel turn reset)
open Actual.Overlap (Pushed)
open Actual.Ancestor.Shift.Scale (Rapid radius)
open Residual (on_slice scale_slice time_limit)
open Actual.Reverse (Cost)
open Actual.Update (average)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)

local notation "q₁" => index Z j
local notation "q₂" => index Z (Neighbor.next j)
local notation "S₀" => panel S j
local notation "π₁" => (fun s => min_le_left (S (j s)) (S (Neighbor.next j s)))
local notation "π₂" => (fun s => min_le_right (S (j s)) (S (Neighbor.next j s)))
local notation "σ₀" => scan p j x y n
local notation "G₁" => left p j x y n
local notation "G₂" => right p j x y n
local notation "L₀" => law p j

variable {α : ℕ → ℝ} {K : ℕ}

open Evaluation (covariance field reading rawRow firstSample secondSample velocity)
open Actual.Reverse (lift)
open Center (observe)
open Exact (Local)
open Actual.Update (Layers)

local notation "u₁" => first p d j x y n
local notation "u₂" => second p d j x y n
local notation "ξ₀" => coefficient p j x
local notation "Z₀" => (fun s => q₂ (s,0))

open Exact (Local)
open Residual (absorb_nat)
variable {U V : Time → Layers A} {C : ℕ}

section

theorem control (hy : PositiveScale l y) (hroom : window y =o[l] fun s => (lower α s:ℝ))
    (hk : 2 ≤ k)
    (hU : Local l y q₂ 6 U) (hV : Local l y q₂ 6 V) (he : Local l y q₂ K (U-V))
    (hrows : ∀ᶠ s in l, ∀ a ≤ radius α C s, ∃ h : a ≤ S₀ s,
      Rows (q₂ (s,0)) k (y s^K) (average (L₀ s) (S₀ s) + G₁ s)
        (average (L₀ s) (S₀ s) + G₂ s) h) :
    ∀ᶠ s in l, ∀ a ≤ radius α C s, ∃ h : a ≤ S₀ s,
      ∀ {u v : ℕ} (hu : u ≤ a) (hv : v ≤ a),
        window α s^2 ≤ (u:ℝ) → window α s^2 ≤ (v:ℝ) →
        ∀ f : Test A a, (∀ z, |f z| ≤ 1) →
          |observedAt (G₁ s) (L₀ s) (U (s,0)) h hu f -
            observedAt (G₂ s) (L₀ s) (V (s,0)) h hv f| ≤ 24*y s^K := by
  obtain ⟨d,hd,h₁⟩ := hU (2*k) (by omega) 1 one_pos
  obtain ⟨e,he₀,h₂⟩ := hV (2*k) (by omega) 1 one_pos
  obtain ⟨c,hc,h₃⟩ := he (2*k) (by omega) 1 one_pos
  filter_upwards [center hy h₁,center hy h₂,center hy h₃,center hy (Exact.Local.summed hU hV one_pos),
    hrows,cut hy hroom hd K,cut hy hroom he₀ K,hy.pos,hy.zero.eventually_le_const one_pos]
    with s h₁ h₂ h₃ h₄ hs ha hb hp hl a hr
  obtain ⟨h,hr⟩ := hs a hr
  have h₅ : y s^6 ≤ 1 := pow_le_one₀ hp.le hl
  refine ⟨h,fun {u v} hu hv hu' hv' f hf => observed hr (L₀ s) (by omega) (by positivity)
    (pow_le_one₀ hp.le hl) hd he₀ hc ⟨_,h₁.mono le_rfl le_rfl h₅,rfl⟩
    ⟨_,h₂.mono le_rfl le_rfl h₅,rfl⟩ ⟨_,h₃,?_⟩ hu hv (ha _ hu') (hb _ hv') hf⟩
  exact h₄

end

section

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 4096 in
theorem samples [l.NeBot] (hp : p.Certified) (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Pushed l y j v.interior p.R p.F)
    (ha : PositiveScale l α) (hfast : Rapid l α y)
    (hroom : window y =o[l] fun s => (lower α s:ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (hn : K+29 ≤ n) (i : I) (C : ℕ) :
    ∀ᶠ s in l, ∀ a ≤ radius α C s, ∃ h : a ≤ S₀ s,
      ∀ {u v : ℕ} (hu : u ≤ a) (hv : v ≤ a),
        window α s^2 ≤ (u:ℝ) → window α s^2 ≤ (v:ℝ) →
        ∀ f : Test A a, (∀ z, |f z| ≤ 1) →
          |firstSample p d n (j s) (h.trans (π₁ s)) hu f i (x s) (y s^16) -
            secondSample p d n (j s) (h.trans (π₂ s)) hv f i (x s) (y s^16)| ≤ y s^K := by
  let : Nonempty I := ⟨i⟩
  have hu := hx.mono fun _ h => h.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  obtain ⟨k,hk,hG⟩ := common p hj hj' hy hr hr' hpush ha hfast hu
    (by omega : 3 ≤ K+9) (by omega : K+9+5 ≤ n) C
  have h₁ := Neighbor.position p.geometry hj hy hr (Neighbor.turn_small hy hu)
  have h₂ := Neighbor.position p.geometry hj' hy hr' (scan_unit p hj hy hpush hu n)
  have hU : Local l y q₂ 6 (u₁ i) :=
    (local_shift hy (Neighbor.index_step Z j) (placed h₁ (d.solved i).tame n)).lower hy (by decide)
  have hV (b : I) : Local l y q₂ 7 (u₂ b) := placed h₂ (d.solved b).tame n
  have hc (b : I) : Bounded l (ξ₀ (B i) y n B b) :=
    coefficients p B.toBasis hj hy hpush hx (B.orthonormal.norm_eq_one i).le n b
  have he := Adjacent.compare p d hp hj hj' hy hr hr' hpush hx i (by omega : K+9+20 ≤ n)
  have ht := control p hy hroom hk hU (blend_local hy hc hV) he hG
  filter_upwards [ht,left_read p d hj hy hr hu n i,
    right_read p d hj hj' hy hr' hpush hu (by omega : 0 < n) i hV,hy.pos,
    absorb_nat hy (by omega : 8+K < K+9) 24] with s hs h₁ h₂ hy hcost a ha
  obtain ⟨h,hs⟩ := hs a ha
  refine ⟨h,fun {u v} hu hv hu' hv' f hf => ?_⟩
  have h₃ := hs hu hv hu' hv' f hf
  rw [h₁ h hu f,h₂ h hv f,← mul_sub,abs_mul,abs_of_pos (pow_pos hy _)] at h₃
  rw [pow_add _ 8 K] at hcost
  exact le_of_mul_le_mul_left (h₃.trans hcost) (pow_pos hy _)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end
