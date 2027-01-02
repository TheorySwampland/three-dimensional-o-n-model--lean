module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Base.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Payment

/-! All basis columns and all coefficients through a fixed order use the same input moment and the same complete set of centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Base

open Critical Reference NonGaussian Filter Asymptotics
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Actual Network Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Weight (actual)
open scoped Classical Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)] [BorelSpace (A × Tag.Bits)]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {v : Model Q Δ m (A × Tag.Bits)} {ν : Collision.State}
    {β : ℝ} {hβ : 0 < β}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {z : Stationary v}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)}
    {f : ℕ → Update.Layers (A × Tag.Bits)}
    {C : Bridge.Calibration hν ε δ M z g w Z hβ r f}
    [FiniteDimensional ℝ (Modes v)] {j : ℕ → ℕ}
    (d : Potential.Directions (Potential.Exact.profile C) z.setup.orthonormalBasis)

open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Actual.Ancestor.Horizon (Wide)
open Meet.Taylor (table)
open Meet.Reading (project)
open Real (exp)
open PowerSeries (coeff)
open Density.Transfer (insertion atLayer extent)
open Potential.Cell (value)
open Potential.Center (corrected)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

local notation "B" => z.setup.orthonormalBasis
local notation "A₀" => A × Tag.Bits
local notation "e₀" => fun s => Depth.move (-(j s:ℤ)) s
local notation "p₀" => Potential.Exact.profile C

open WordJet Finset
variable [l.NeBot]

private theorem cover {k j L : ℕ} (hk : k ≤ j) (hj : 1 ≤ j) :
    (k+1:ℝ)*(exp (-((L+2:ℕ):ℝ)*j)+exp (-((L+2:ℕ):ℝ)*j)) ≤ exp (-(L:ℝ)*j) := by
  have hh : 2 ≤ exp (j:ℝ) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    exact_mod_cast (show 2 ≤ j+1 by omega)
  have hi := Transfer.payment (M := L) (show (0:ℝ) < 1 from one_pos) hk
  rw [mul_one,mul_one] at hi
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
    (add_nonneg (Nat.cast_nonneg _) zero_le_one)).trans hi

theorem uniform (hb : Actual.Bridge.Calibration.Bound hν ε δ M)
    (hw : Wide g l w J (Lag.cellScale j) C.R C.S)
    (ht : ∀ᶠ s in l, j s ≤ actual w J s) (k b : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ L : ℕ, ∃ t : ℕ, ∀ᶠ s in l,
      ∀ {E : Finset Site}, E ⊆ box (extent b (j s)) →
      ∀ x : Modes v, ‖x‖ ≤ 1 → ∀ i : Fin z.rank, ∀ f : (↥E → A₀) → ℝ,
      Moment (table (layers Z s (-(j s:ℤ))) (C.samples s (-(j s:ℤ))).positive E) r 1 f →
      testNorm k 1 (error (atLayer C J s (j s)) 0 (j s) (insertion d s (j s) i)
        x (B i) (box (cutoff j b m t s)) f) ≤ exp (-(L:ℝ)*j s) := by
  let I := Fin (k+1) × Fin z.rank
  choose r hr h using fun a : I => coefficient d hb hw ht a.1.val b a.2
  refine ⟨max 2 (univ.sup r),le_max_left ..,fun L => ?_⟩
  choose t hₜ using fun a : I => h a (L+2)
  refine ⟨univ.sup t,?_⟩
  have hu := eventually_all.mpr fun a : I => hₜ a (univ.sup t) (le_sup (mem_univ a))
  filter_upwards [hu,(Lag.cell_top hw).eventually_ge_atTop (k+1)]
    with s hs hj E hE x hx i f₀ hf
  refine le_trans (Transfer.norm_le ?_) (cover (by omega : k ≤ j s) (by omega))
  intro q hq
  let a : I := (⟨q,Nat.lt_succ_of_le hq⟩,i)
  exact hs a hE x hx f₀ (weaken _ (lt_of_lt_of_le (by decide : 0 < 2) (hr a))
    ((le_sup (f := r) (mem_univ a)).trans (le_max_right ..)) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Base
end
