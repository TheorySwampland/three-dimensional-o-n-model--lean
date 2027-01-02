module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Modulo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Blend

/-! Use the two original layer sums in the differentiated adjacent comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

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

open Actual.Overlap (Trial)
open Actual.Overlap.Neighbor (index panel reset turn)
open Actual.Overlap

variable {n k : ℕ} {x : ℕ → X}
local notation "q₁" => index Z j
local notation "q₂" => index Z (Neighbor.next j)
local notation "S₀" => panel S j
local notation "π₁" => (fun s => min_le_left (S (j s)) (S (Neighbor.next j s)))
local notation "π₂" => (fun s => min_le_right (S (j s)) (S (Neighbor.next j s)))
local notation "σ₀" => scan p j x y n
local notation "H₁" => Placement.field hκ p.lower p.Y p.R j y (turn y x) n ∘ after
local notation "H₂" => Placement.field hκ p.lower p.Y p.R (Neighbor.next j) y (reset y
    (scan p j x y n)) n

open Actual.Residual (scale_slice time_limit next_slice)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Perturb.Pick (evaluate)

variable {τ : ℝ} {ξ : X}
local notation "P₁" => read p j p.Y after q₂
local notation "P₂" => read p (Neighbor.next j) p.Y id q₂
local notation "hh₂" => (fun s : Time => (p.hh _ : Homogeneous (q₂ s)))
local notation "y₀" => (fun s : Time => y (Prod.fst s))

open scoped RealInnerProductSpace
variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)

open Exact (Local Normal Paired Evolves)

def coefficient (j : ℕ → ℕ) (x : ℕ → X) (ξ : X) (y : ℕ → ℝ) (n : ℕ)
    (B : OrthonormalBasis I ℝ X) (b : I) (s : ℕ) :=
  B.toBasis.repr (tangent p j x ξ y n s) b

def second (j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (n : ℕ) (b : I) :=
  Placement.field hκ p.lower (d.V b) p.R (Neighbor.next j) y (reset y
    (scan p j x y n)) n

def first (j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (n : ℕ) (i : I) :=
  Placement.field hκ p.lower (d.V i) p.R j y (turn y x) n ∘ after

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
theorem pair [l.NeBot] (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Overlap.Pushed l y j v.interior p.R p.F)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (i : I) (hn : k+14 ≤ n)
    (hz : ∀ b, Local l y q₂ 7 (second p d j x y n b)) :
    Paired l y hh₂ k (first p d j x y n i)
      (blend (coefficient p j x (B i) y n B) (second p d j x y n)) := by
  intro M hM τ hτ
  let c := coefficient p j x (B i) y n B
  have ht := modulo p d hj hj' hy hr hr' hpush hx i (by omega : k+1+13 ≤ n) hτ
  have h₀ := hx.mono fun _ h => h.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have hu := sum p (next_slice hy τ) (index_left p hj hy hr hτ) (fun _ => rfl) hj hy hr
    (Neighbor.turn_small hy h₀) (Perturb.field_converges (d.solved i)) n
  have hv (b : I) := sum p (ρ := id) tendsto_id (index_right p hj' hy hr' hτ) (fun _ => rfl)
    hj' hy hr' (scan_unit p hj hy hpush h₀ n)
    (Perturb.field_converges (d.solved b)) n
  obtain ⟨e,he,t,ht',u,hv₀⟩ := ht.estimate (scale_slice hy τ) (Nat.lt_succ_self _) M hM
  refine ⟨e,he,t,ht',u,?_⟩
  filter_upwards [hv₀,hu,eventually_all.mpr hv,blend_sum hz hτ c] with s h₁ h₂ h₃ h₄
  have h₅ : summed (q₂ s) (blend c (second p d j x y n) s) =
      ∑ b, c b s.1 • evaluate (read p (Neighbor.next j) (d.V b) id q₂ s)
        (reset y σ₀ s.1) n (y s.1) :=
    h₄.trans (sum_congr rfl fun b _ => congrArg (c b s.1 • ·) (h₃ b))
  erw [h₅,first,Function.comp_apply,h₂]
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
